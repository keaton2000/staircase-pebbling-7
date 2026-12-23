#set document(title:"The optimal pebbling numbers of width-seven staircase graphs",author:("Keaton Botha","GPT 6.3 Astra"),keywords:("graph pebbling","staircase graphs","Lean 4"))
#let ink=rgb("142d44")
#let blue=rgb("175872")
#let mid=rgb("537080")
#set page(paper:"a4",margin:(x:27mm,top:25mm,bottom:24mm),
 header:context if counter(page).get().first()>1 [
   #set text(size:9pt,fill:mid)
   #smallcaps[Botha and GPT 6.3 Astra] #h(1fr) Optimal pebbling of width-seven staircases
   #v(-5pt)#line(length:100%,stroke:.45pt+rgb("9caeb8"))
 ], footer:context align(center,text(size:9.5pt,fill:ink,counter(page).display("1"))))
#set text(font:"Libertinus Serif",size:12.3pt,lang:"en")
#set par(justify:true,leading:.74em,spacing:.93em)
#show math.equation: set block(above: .85em,below:.85em)
#show heading: set text(fill:ink)
#show heading.where(level:1): set text(size:16.5pt)
#show heading.where(level:2): set text(size:12.7pt)
#show raw: set text(size:.83em)
#show link: set text(fill:blue)
#let th(label,body)=block(breakable:false)[#text(fill:ink,weight:"bold",label) #emph(body)]
#let tab(..args)=align(center,block(width:100%)[
 #set text(size:11.4pt)
 #set table(stroke:none,inset:(x:5pt,y:5pt),fill:(x,y)=>if y==0 {rgb("e6eff3")})
 #table(..args)
])
#let note(body)=block(inset:(x:3mm),text(size:10.1pt,body))
#let qed=h(1fr)+[$square.stroked$]
#let br=pagebreak
#let num(n)=h(1fr)+text(size:10pt)[(#n)]
#let alg(body)=block(width:100%,inset:9pt,fill:rgb("f2f6f7"),body)
#align(center)[
 #v(4mm)
 #text(size:23pt,fill:ink,weight:"semibold")[The optimal pebbling numbers of#(linebreak())width-seven staircase graphs]
 #v(3mm)
 #text(size:14pt)[Keaton Botha and GPT 6.3 Astra#super[∗]]
 #v(1mm)
 #text(size:9.5pt,fill:mid)[∗ AI coauthor]
 #v(1mm)
 #text(size:10pt,fill:mid)[22 December 2026]
]
#v(2mm)
#block(inset:(x:5mm))[
 #set text(size:11pt)
 *Abstract.* We determine the optimal pebbling numbers of both orientations of the width-seven staircase for every length. In the range $n ≥ 10$, the unprimed formula proposed by Győri, Katona, Papp and Tompkins fails exactly at $n=11$ and $n=13$. The primed prediction holds throughout its stated range. The length-11 counterexample was reported by iimizu. At length 13, concatenation of known distributions gives an upper bound of 15. We prove that 15 is optimal and rule out all further exceptions. The lower bound uses a potential indexed by orientation, length modulo four and two integers measuring the supply of pebbles at a cut. A finite computation verifies the induction step. A Lean 4 formalization proves the result directly for the lattice game.
]
#note[*Keywords.* Optimal pebbling, staircase graphs, square lattice, computer-assisted proof. \
*2020 Mathematics Subject Classification.* 05C57, 05C85.]
= 1. Introduction
A pebbling move removes two pebbles from one vertex and puts one on a neighbour. A distribution is _solvable_ if each vertex can receive a pebble in some sequence of moves, possibly empty. Each target is considered separately from the original distribution. The minimum size of a solvable distribution is the optimal pebbling number $pi_"opt"$ \[1\].

For $p in {0,1}$ let $G_p(n)$ be the subgraph of the integer square lattice induced by
$ 1 ≤ i+j ≤ 7, quad p ≤ i-j < p+n. $
Write $u(n)=pi_"opt"(G_0(n))$ and $v(n)=pi_"opt"(G_1(n))$. In the notation of \[2\], these are the numbers for $S_(7,n)$ and $S'_(7,n)$ respectively.
#th("Theorem 1.")[
For every integer $n ≥ 10$,
$ u(n) = cases(n+2 & "if " n " is even or " n in {11,13}, n+3 & "otherwise"), $
$ v(n) = cases(n+1 & "if " n equiv 3 mod 4, n+2 & "otherwise"). $
The values for $0 ≤ n < 10$ are given in Table 1.
]
#br()
== 1.1. Small lengths and historical context
#tab(columns:(auto,)+(1fr,)*10,align:center,
 [$n$],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],
 [$u(n)$],[0],[3],[5],[6],[6],[6],[7],[8],[10],[11],
 [$v(n)$],[0],[4],[5],[5],[6],[7],[7],[8],[10],[12])
#note[*Table 1.* The two orientations below the range of Conjecture 2.15. The empty graph has no targets. Its empty distribution is solvable.]

Győri, Katona, Papp and Tompkins \[2\] proved bounds of $n+1$ and $n+3$ for the nonempty width-seven strips. Conjecture 2.15 of their preprint predicts $u(n)=n+2$ at even lengths and $u(n)=n+3$ at odd lengths for $n ≥ 10$. It also proposes the two odd-length values of $v$ in Theorem 1. At even lengths the two graphs are isomorphic. We use the numbering of the preprint throughout.

The difficulty of the lower bound is already visible in \[2, Section 2\] and Papp’s thesis outline \[3, Section 4\]. Their approach uses the distribution induced on a path of columns. With $n+1$ pebbles, one can make every vertex of that path separately capable of receiving two pebbles. The path argument then ceases to guarantee a useful cut.

In November 2026, iimizu \[4\] reported a 13-pebble distribution for $G_0(11)$ and computational evidence of optimality. The construction alone contradicts the proposed value 14. The same report uses relaxed intervals to rule out candidate column totals. Our proof adapts that idea and the cut potential used in the width-eight project \[5\]. Here both the orientation of the next column and the residual length class enter the potential.

== 1.2. Two distinct issues in the earlier statement
At length 13 the upper bound follows from the earlier constructions for lengths seven and six. Section 3 explains this observation. The lower bound must still rule out 14 pebbles, and the general result must exclude comparable savings at every larger odd length.

There is also a discrepancy outside the conjecture’s range. The sharpness list in \[2, Theorem 2.14\] includes $S_(7,8)$, which would give 9. Figure 11 of that preprint shows piles of 2 and 8. We obtain 10. The same list includes every primed length congruent to 3 modulo 4. At length 3 the primed minimum is 5. We treat the short graphs explicitly.
#br()
= 2. Coordinates and reachability
Number the columns from $j=1$ to $n$. At a point $(i,k)$ in column $j$ write $c=i-k=p+j-1$ and $s=i+k$. The two diagonal coordinates have the same parity. In increasing row order, starting with row zero, use
$ s(c,r)=cases(2+2r & "for even " c ", " 0 ≤ r ≤ 2, 7-2r & "for odd " c ", " 0 ≤ r ≤ 3). $
Call the two column types narrow and wide. Assign the label $4j+r$. The fourth label slot of a narrow column is unused.

#th("Lemma 2.")[
The labelling is bijective onto the used slots. Two used slots $(j,r)$ and $(j',r')$ are adjacent if and only if $|j-j'|=1$ and $r+r' in {2,3}$.
]
*Proof.* Recover the point as $((s+c)/2,(s-c)/2)$. Both entries are integers and the inverse is unique. A unit step changes both diagonal coordinates by one in absolute value. Conversely any such pair of changes gives a unit step. Between consecutive columns, subtracting the wide transverse coordinate from the narrow one gives $2(r+r')-5$. The two possible row sums follow. #qed

#let strip(p,n,stones,scale:1)={
 let step=36pt*scale
 let width=(n - 1)*step + 22pt
 let xy(j,s)=(11pt+j*step,10pt+(7 - s)*13pt*scale)
 box(width:width,height:98pt*scale+12pt)[
 #for j in range(n - 1) {
  for s in range(1,8) {
   if calc.rem(j+p+s,2)==0 {
    for t in (s - 1,s+1) {
     if t>0 and t < 8 {place(top+left,line(start:xy(j,s),end:xy(j+1,t),stroke:.75pt+rgb("8da7b1")))}
    }
   }
  }
 }
 #for j in range(n) {
  for s in range(1,8) {
   if calc.rem(j+p+s,2)==0 {
    let (x,y)=xy(j,s)
    let v=stones.at(str(j+1)+"-"+str(s),default:0)
    let radius=if v>0 {6.8pt} else {2.6pt}
    place(top+left,dx:x - radius,dy:y - radius,circle(radius:radius,fill:if v>0 {blue} else {white},stroke:.8pt+ink,inset:0pt,align(center+horizon,if v>0 {text(fill:white,size:9pt,str(v))})))
   }
  }
  place(top+left,dx:xy(j,1).at(0) - 6pt,dy:14pt+78pt*scale,box(width:12pt,align(center,text(size:9pt,fill:mid,str(j+1)))))
 }
 ]
}
#align(center)[#strip(0,5,(:)) #h(10mm) #strip(1,5,(:))]
#note[*Figure 1.* $G_0(5)$ on the left and $G_1(5)$ on the right. The vertical coordinate is $s$ and the numbers below are column indices. The graphs have 17 and 18 vertices respectively.]

A segment obtained by skipping $a$ columns starts in orientation $(p+a) mod 2$. Translation of the column index preserves the row rule if we use this orientation. For even $n$, reversal interchanges the two orientations and preserves adjacency.

A distribution will be identified with the sorted bag of its labels, allowing repetitions. Reachability is monotone under addition of pebbles since an extra pebble can simply be left in place. This observation lets us solve a target in any substrip whose distribution is contained in the full one.

#br()
= 3. Constructions
== 3.1. Finite witnesses
Write $U_j$ and $V_j$ for the following distributions on $G_0(j)$ and $G_1(j)$ respectively. An exponent records multiplicity. Commas separate occupied labels. For example, $12^2$ means two pebbles at label 12.
#tab(columns:(auto,1fr,auto),align:(left,left,right),
 [Piece],[Occupied labels],[Size],
 [$U_1$],[$4,5,6$],[3],
 [$V_1$],[$4,5,6,7$],[4],
 [$U_2$],[$4^2,8,9^2$],[5],
 [$V_2$],[$8^2,9,10^2$],[5],
 [$U_3,U_4,U_5$],[$12^2,13^2,14^2$],[6],
 [$V_3$],[$8^2,10,13^2$],[5],
 [$V_4$],[$8,13^4,14$],[6],
 [$V_5,V_6$],[$13^2,14^2,17^3$],[7],
 [$U_6$],[$13^2,17^2,18^2,21$],[7],
 [$U_7$],[$17^4,18^4$],[8],
 [$U_8$],[$17^4,18^4,28,30$],[10],
 [$V_8$],[$8,10,21^4,22^4$],[10],
 [$U_9$],[$13^2,17,20^2,21^3,25,29^2$],[11],
 [$V_9$],[$17^7,21,25^2,32,34$],[12],
 [$U_(10)$],[$13^2,17^2,18^2,29^4,36,38$],[12],
 [$V_(10)$],[$8,10,17^4,29^2,30^2,33^2$],[12])
#note[*Table 2.* Finite distributions. In a row with several pieces the same label list is tested on each graph separately.]

#th("Lemma 3.")[
Every distribution in Table 2 is solvable.
]
*Proof.* For each used label $t$, evaluate $H_t(D)$ by the following recurrence. It is true if $t in D$. Otherwise it is the disjunction, over every $x$ occurring at least twice and every neighbour $y$ of $x$, of
$ H_t((D - {x,x}) + {y}). $
Here subtraction and addition count multiplicities. The empty disjunction is false. Each step loses one pebble, so induction on size identifies the predicate with reachability. Evaluation gives true for every target in every listed case. The supplement contains an explicit successful move list for each test in `Pieces.lean` and a separate evaluation in `replay.py`. #qed
#br()
== 3.2. Overlap and repetition
#th("Lemma 4 (gluing).")[
Suppose two solvable pieces occupy consecutive intervals which may overlap. If the placements agree on their intersection and the column types match, their union, counting the intersection once, is solvable.
]
*Proof.* For any target choose a piece containing it. Embed the moves for that piece by adding four times its column offset to every label. Lemma 2 preserves edges, and monotonicity permits the other pebbles to remain unused. #qed

The periodic primed construction of \[2, Figure 10\] admits a particularly short verification by overlap. For $t ≥ 0$ let $P_t$ occupy $G_1(7+4t)$. Put four pebbles in the central row of each column $4,8,…,4+4t$. Put one pebble in each outer row of columns 2 and $6+4t$. All occupied columns are narrow.
#align(center)[#strip(1,11,("2-2":1,"2-6":1,"4-4":4,"8-4":4,"10-2":1,"10-6":1),scale:1.07)]
#note[*Figure 2.* The distribution $P_1$. The three intervals 1–4, 4–8 and 8–11 share the stacks at columns 4 and 8. Each filled vertex is marked with its multiplicity.]

#th("Lemma 5.")[
$P_t$ is solvable and has size $8+4t$.
]
*Proof.* The first four columns, each block from one central stack to the next inclusive, and the last four columns have these local descriptions.
#tab(columns:(1fr,auto,auto,auto),align:(left,center,center,left),
 [Interval],[$p$],[Length],[Local labels],
 [First],[1],[4],[$8,10,17^4$],
 [Between stacks],[0],[5],[$5^4,21^4$],
 [Last],[0],[4],[$5^4,12,14$])
Each passes the recurrence of Lemma 3. For instance, in the first interval, playing $17 arrow.r 13$ twice, followed by $13 arrow.r 10$ and $10 arrow.r 4$, reaches the first target. The adjacent intervals agree on their common stack. Apply Lemma 4 successively, including when $t=0$ and the two end intervals meet directly. There are $t+1$ stacks and four singles. #qed

#br()
== 3.3. All lengths and the two exceptions
For disjoint concatenation write $A B$, where the second piece begins immediately after the first. Its orientation is the initial orientation plus the length of $A$, reduced modulo two. Its size is added in full.

#th("Proposition 6.")[
The entries in Table 1 and the two expressions in Theorem 1 are upper bounds.
]
*Proof.* The empty placement covers length zero. Table 2 supplies the witnesses up to length 10 with the sole missing case $G_1(7)$ supplied by $P_0$. At lengths 11 through 14 the following choices suffice.
#tab(columns:(auto,1fr,auto,1fr,auto),align:center,
 [$n$],[Unprimed],[Size],[Primed],[Size],
 [11],[$U_5 V_6$],[13],[$P_1$],[12],
 [12],[$U_5 P_0$],[14],[$P_0 U_5$],[14],
 [13],[$U_7 V_6$],[15],[$V_6 P_0$],[15],
 [14],[$U_7 P_0$],[16],[$P_0 U_7$],[16])
For $n ≥ 15$ let $P$ denote the unique piece $P_t$ which brings the length in its entry to $n$. Each entry containing $P$ leaves a length of at least seven congruent to three modulo four.
#tab(columns:(auto,1fr,auto,1fr,auto),align:center,
 [$n mod 4$],[Unprimed],[Size],[Primed],[Size],
 [0],[$U_5 P$],[$n+2$],[$P U_5$],[$n+2$],
 [1],[$U_5 P U_5$],[$n+3$],[$V_6 P$],[$n+2$],
 [2],[$U_7 P$],[$n+2$],[$P U_7$],[$n+2$],
 [3],[$U_7 P U_5$ #super[∗]],[$n+3$],[$P$],[$n+1$])
#note[∗ For $n=15$ use $U_5 V_(10)$, of size $6+12=18$. The displayed three-piece choice applies from 19 onward.]

The length of $P$ is odd, so any piece following it begins narrow. Each of $U_5,U_7,V_6,P$ costs its length plus one. The sizes therefore follow by addition, and Lemma 4 gives solvability. #qed

The two exceptional placements use precisely the same right piece. At length 11 the partition into lengths five and six is the one identified in \[4\]. At length 13 the cut after column seven gives $8+7=15$. The earlier constructions in \[2\] already supply the component sizes. For the converse we must exclude every possible placement, including those whose successful moves cross the indicated cuts.
#align(center)[#box[
 #place(top+left,line(start:(214.6pt,0pt),end:(214.6pt,80pt),stroke:(paint:mid,thickness:.8pt,dash:"dashed")))
 #strip(0,13,("4-5":4,"4-3":4,"10-5":2,"10-3":2,"11-4":3),scale:.87)
]]
#note[*Figure 3.* The 15-pebble placement on $G_0(13)$. The dashed line separates $U_7$ from $V_6$. Each target can be reached without crossing this line.]


#br()
= 4. Contraction of an interval
Represent a placement by a list $A$ of columns. Each column is a sorted list of row indices with repetitions. Let $n(A)$ denote its number of columns and $P(A)$ its pebble count. Write $b B$ for a first column followed by a list. Distinguish the empty list $epsilon$ from a list of one empty column.

Adjoin two helpers, each a new vertex joined to every used slot at the corresponding end. When the interval has one column both helpers meet that column. A helper may be used in a move but is never a target. Let $Q(p,l,A,h)$ mean that every ordinary vertex is reachable with initial supplies $l$ and $h$ on the left and right helpers, respectively. For the empty strip this holds vacuously.

#th("Lemma 7 (one-column projection).")[
If $Q(p,l,b B,h)$ and $c=|b|$, then $Q(1-p,floor(l/2)+c,B,h)$. Deleting the last column instead changes $h$ to $floor(h/2)+c$ for its size $c$ and leaves $p$ unchanged.
]
*Proof.* Assume $B$ nonempty. Project each configuration by retaining $B$ and the right helper and assigning to the new left helper the total on the deleted column plus half the old left supply rounded down. Starting at the projected distribution, simulate a sequence so that at each stage the retained configuration dominates the projection vertex by vertex.

A move from the old helper to the deleted column changes the projected supply by $-1+1=0$. In reverse it removes two pebbles and increases the rounded half by at most one. Skip either move. A move from the deleted column to $B$ can be made from the new helper, since its projected supply is then at least two. A move back deposits a pebble on that helper. Copy the remaining moves. No edge lies within one column. Domination is thus preserved, including at the chosen target. At the right end the same argument leaves the starting orientation unchanged. #qed

Put $R(epsilon)=0$, $R(b B)=c+floor(R(B)/2)$, $X(l,epsilon)=l$ and $X(l,b B)=X(floor(l/2)+c,B)$. Repeated projection gives
$ Q(p,L,J W T,0) ==> Q((p+n(J)) mod 2,X(L,J),W,R(T)). $
An ordinary solution implies $Q(p,0,A,0)$. Therefore failure in a projected interval excludes every proposed ordinary solution giving that projection. A converse would be unsafe, since helpers allow additional moves.

#br()
= 5. The potential
A repeated piece of four columns costs four additional pebbles. Define the excess $D(A)=P(A)-n(A)$. For a suffix of orientation $p$ put $m=n(A) mod 4$ and $r=R(A)$. The number $r$ describes the contraction of the suffix itself. Its actual right helper still has zero pebbles.
$ V(p,m,l,r)=floor(r/2)-floor(l/2)+delta(p,m,l,r). $
Set $delta=0$ for $l ≥ 8$. If $l<8$ and $r ≥ 8$, set $delta=-1$. For smaller supplies use Table 3. The table defines a candidate bound. Section 7 proves its validity for every length.

#tab(columns:(auto,)+(1fr,)*4,align:center,
 [$p=0$, $l$],[$m=0$],[$m=1$],[$m=2$],[$m=3$],
 [0],[`02110111`],[`21111111`],[`21110112`],[`21111101`],
 [1],[`02110111`],[`21011111`],[`21100112`],[`21110001`],
 [2],[`12111211`],[`01121212`],[`21011222`],[`12110112`],
 [3],[`12111211`],[`01111212`],[`21011222`],[`12100112`],
 [4],[`12122212`],[`12122222`],[`01122222`],[`11011222`],
 [5],[`12122212`],[`12122222`],[`01122222`],[`11011222`],
 [6],[`22222222`],[`22222222`],[`12222222`],[`21122222`],
 [7],[`22222222`],[`22222222`],[`12222222`],[`21122222`])
#tab(columns:(auto,)+(1fr,)*4,align:center,
 [$p=1$, $l$],[$m=0$],[$m=1$],[$m=2$],[$m=3$],
 [0],[`02111111`],[`22121112`],[`21110112`],[`21111111`],
 [1],[`02111001`],[`22011112`],[`21000112`],[`21110101`],
 [2],[`12121111`],[`01121222`],[`11011222`],[`12111212`],
 [3],[`12120111`],[`01121222`],[`11011222`],[`12110112`],
 [4],[`12111212`],[`12222222`],[`01122222`],[`11121222`],
 [5],[`12111212`],[`12222222`],[`01122222`],[`11111222`],
 [6],[`22122222`],[`22222222`],[`12222222`],[`22122222`],
 [7],[`22122222`],[`22222222`],[`12222222`],[`22122222`])
#note[*Table 3.* The digit in position $r+1$ of each eight-digit word is $delta(p,m,l,r)$ for $0 ≤ r ≤ 7$. The two panels give the initial column types. The array `bonus` in `Lower.lean` uses zero-based index $256p+64m+8l+r$.]
For instance, $V(0,0,0,0)=0$ is forced as an upper limit on any valid lower estimate by the empty strip. The desired excess for a positive multiple of four is two. The distinction between these cases will enter through a minimum length condition in Section 8.

As an example of a nonzero correction, take $p=0$, $m=1$, $l=0$ and $r=1$. The second digit of the word 21111111 gives $V=1$. That bound is attained by $U_5$, whose column totals are $(0,0,6,0,0)$. The same parameters occur in the test for lengths $9+4t$, where the required excess rises to two. The restriction on the length is therefore necessary.
#br()
== 5.1. Removing a column
Let $A=b B$, $c=|b|$ and $y=R(B)$. After removing $b$ the parameters become
$ p'=1-p, quad m'=(m+3) mod 4, quad x=floor(l/2)+c, quad y. $
In particular $r=c+floor(y/2)$. For fixed $r$ the possible pairs $(c,y)$ are exhausted by
$ 0 ≤ c ≤ r, quad y in {2(r-c),2(r-c)+1}. $
Carry a signed integer $s$ along the search, initially the negative of the desired lower bound on $D(A)$. For $z=s+c-1$ we have the exact identity
$ D(A)+s=D(B)+z. $
The scalar inequality $z+V(p',m',x,y) ≥ 0$ will close this case as soon as the potential estimate is available on the shorter list $B$.

#th("Lemma 8 (large supplies).")[
If $l ≥ 8$ or $r ≥ 8$, then
$ V(p,m,l,r) ≤ c-1+V(p',m',x,y). $
]
*Proof.* Set $a=floor(l/2)$ and $d=floor(y/2)$. With $delta'$ denoting the correction at the new parameters, the right side minus the left side is
$ c-1+a+d-floor((a+c)/2)-floor((d+c)/2)+delta'-delta. $
It is at least $(a+d)/2-1+delta'-delta$. If $l ≥ 8$, then $a ≥ 4$, $delta=0$ and $delta' ≥ -1$, which suffice.

Otherwise $r ≥ 8$ and $delta=-1$. If $y<8$, then $delta' ≥ 0$, so the difference is at least $(a+d)/2$. If $y ≥ 8$, then $d ≥ 4$ and $delta' ≥ -1$. Again the difference is nonnegative. #qed

This reduces unbounded supplies to a finite table. In particular, the proof does not assume any bound on the number of pebbles that a single column may carry. A successor of a small state can have large supplies, and the same definition of $V$ applies there.

For small supplies the inequality in Lemma 8 can fail. A sequence of such transitions prescribes increasingly specific placements. The next step uses the resulting information to eliminate placements that cannot solve a target even with projected helpers.

#br()
= 6. Finite interval exclusions
== 6.1. The test on a fixed interval
Given an interval and the two supplies in Lemma 7, form the bag $M$ including the helper pebbles. For a used target $t$ test whether $H_t(M)$ from Lemma 3 is false, now on the augmented graph. An exhaustive description of the failure predicate is
#alg[```
Fails(M, t):
    if t occurs in M: return false
    for each x occurring at least twice in M:
        for each neighbour y of x:
            N = M minus two copies of x plus one copy of y
            if not Fails(N, t): return false
    return true
```]
A successful sequence to a missing target has one of the displayed first moves, and every successful continuation gives such a sequence. The recursion terminates even when the graph contains cycles, since the pebble count decreases by one.

Two reductions speed up the test. First, for a fixed graph and target, one may store bags already shown to fail. Permuting a bag does not affect legal moves. Thus retrieving an earlier failure on a sorted bag is sound. Second, for any nonnegative weight $w$ satisfying $w(y) ≤ 2w(x)$ on every directed edge, the sum of the pebble weights cannot increase. A bag whose sum is strictly below $w(t)$ fails. This also applies to the bag after a proposed first move. The formalization checks the inequalities before using the weights. In the Python replay we use $2^(M_0-d(x,t))$ on the target component, where $M_0$ is its greatest distance from $t$, and zero elsewhere.

== 6.2. Encoding an exclusion
Suppose the exposed prefix, including the latest column, is $J W$ and the unseen tail has contraction $y$. A positive instruction $u$ selects
$ w=floor(u/64), quad i=u mod 64. $
Take $W$ to be the last $w$ exposed columns. Renumber it from one. Test target $4+i$ in orientation $(p_0+n(J)) mod 2$ with supplies $X(L,J)$ and $y$, where $p_0,L$ are the original orientation and left supply. The replay requires an available nonempty interval and a genuine target. A proved failure contradicts Lemma 7.

The data are strings whose characters have code point $256+u$. A zero instruction requests further descent. The checker determines which branches require instructions, so the data cannot silently omit a case.


#br()
= 7. The lower bound on a suffix
#th("Proposition 9.")[
For all $p in {0,1}$, $l ≥ 0$ and column lists $A$ with $Q(p,l,A,0)$,
$ D(A) ≥ V(p,n(A) mod 4,l,R(A)). $
]
== 7.1. The traversal
Here is the finite computation used in the induction. Fix initial parameters $p_0,L$ and bounds $a,b$ on the original length, with $b=0$ denoting no upper bound. A call stores an exposed prefix $U$, orientation $p$ of the remaining list, residue $m$ of its length, supplies $l,r$ as in Section 5, credit $s$, and remaining depth $d$. The desired inequality at this call is $D(A)+s ≥ 0$ for the unseen remainder $A$. The initial prefix is empty, and the depth is 22.

#alg[```
Visit(U, p, m, l, r, s, d):
    reject if d = 0
    reject if |U| >= a and m = 0 and r = 0 and s < 0
    if b > 0 and |U| >= b: accept this call
    p' = 1-p
    m' = (m+3) mod 4
    for c = 0,...,r:
        x = floor(l/2)+c
        z = s+c-1
        for y in [2(r-c), 2(r-c)+1]:
            if z + V(p',m',x,y) >= 0: continue to next y
            for C in nondecreasing lists of c row indices:
                read u, rejecting if unavailable
                if u = 0:
                    Visit(UC, p', m', x, y, z, d-1)
                else:
                    check u on UC with right supply y
                    reject unless the exclusion is verified
    accept if every required check succeeds
```]
Here $|U|$ counts columns. The lists use $0,1,2,3$ in lexicographic order, including the empty list at $c=0$. At a narrow column this checks a superset of actual placements. The unused slot is isolated and is never a target. Every genuine placement occurs in the loop.

The first length test protects the empty remainder. The search must still consider a nonempty remainder with $r=0$. For example, an empty column followed by a column with one pebble has contraction zero.
#br()
== 7.2. Why a successful traversal suffices

#th("Lemma 10 (soundness of a call).")[
Fix an original list of length $N$ in the permitted range with $Q(p_0,L,U A,0)$. Suppose that $l=X(L,U)$, $p=(p_0+n(U)) mod 2$, $m=n(A) mod 4$ and $r=R(A)$. Assume Proposition 9 for lists shorter than $N$. If the call in Section 7.1 succeeds, then $D(A)+s ≥ 0$.
]
*Proof.* Induct on the depth budget. A call with zero remaining budget cannot succeed. If $A$ is empty, $n(U)=N ≥ a$, $m=r=0$, and the second line forces $s ≥ 0$. If $A$ is nonempty, then $n(U)<N$, so the upper limit cannot end this call.

Write $A=C T$. Its column size and the value $R(T)$ occur in the two numerical loops. Lemma 7 gives $Q(p',x,T,0)$. When $z+V(p',m',x,y) ≥ 0$, the assumed shorter-length inequality gives $D(T)+z ≥ 0$. This is exactly the claim by Section 5.1.

Otherwise the sorted list $C$ occurs in the row loop. A positive instruction would prove an unreachable target on a projection of the assumed solution. This is impossible by Lemma 7. The instruction must therefore be zero and the child call must succeed. All parameters are updated according to the contraction formulas, and the budget is smaller. The induction on depth gives $D(T)+z ≥ 0$ as required. #qed

*Proof of Proposition 9.* Induct strongly on the length $N$, simultaneously for both orientations and all left supplies. If $l ≥ 8$ or $r ≥ 8$ and the list is nonempty, contract the first column and apply the induction hypothesis and Lemma 8. For an empty list in this range we have $r=0$ and $V=-floor(l/2) ≤ 0$.

For $l,r<8$, set $a=b=0$ and $s=-V(p,m,l,r)$. The finite assertion is that the traversal accepts for all
$ 2 dot 4 dot 8 dot 8=512 $
choices of $p,m,l,r$. Computation with the streams in `Tables.lean` verifies this assertion (Section 9). Lemma 10 with empty prefix proves the claim. #qed

The depth limit bounds the work within a single induction step. A longer graph can require successive uses of the shorter-length inequality without any bound on the original length.

One can also dispense with the instructions in principle. At a row placement with negative residual credit, test every available trailing interval and used target. If no failure is found, descend. Any branch closed by a supplied interval would be closed by this exhaustive alternative. The instructions make it possible to reproduce the proof while avoiding those extra tests.
#br()
= 8. Sharp bounds at the ends
For the original graph take $L=0$. To require excess at least $k$, start with $s=-k$. Lemma 10 now applies unconditionally because Proposition 9 holds at every length. If $r ≥ 8$, the potential already gives $floor(r/2)-1 ≥ 3$. For $0 ≤ r < 8$, the following calculation suffices.
#th("Lemma 11.")[
For each row of Table 4, every solvable placement with the indicated orientation and length has excess at least $k$.
]
#tab(columns:(auto,1fr,auto,1fr,auto),align:center,
 [$p$],[Length condition],[$k$],[Instructions],[Failures],
 [0],[$n=1$],[2],[6],[4],
 [1],[$n=1$],[3],[42],[26],
 [0],[$n=3$],[3],[12,412],[8,708],
 [1],[$n=3$],[2],[336],[316],
 [0],[$4+4t$],[2],[2],[2],
 [1],[$4+4t$],[2],[2],[2],
 [0],[$5+4t$],[1],[0],[0],
 [1],[$5+4t$],[2],[0],[0],
 [0, 1],[$6+4t$],[1],[0],[0],
 [0, 1],[$7+4t$],[1],[0],[0],
 [0],[$9+4t$],[2],[7,585],[7,017],
 [1],[$n=9$],[3],[110,797],[87,606],
 [0],[$10+4t$],[2],[4,224],[3,789],
 [1],[$10+4t$],[2],[4,450],[4,250],
 [0],[$11+4t$],[2],[5,250],[4,646],
 [0],[$15+4t$],[3],[271,463],[211,349],
 [0],[$17+4t$],[3],[261,082],[216,509])
#note[*Table 4.* Here $t$ ranges over nonnegative integers. Two rows group identical zero counts for both orientations. Failures count successful interval exclusions.]

*Proof.* For a row of the form $a+4t$ set $b=0$. For a singleton set $a=b=n$. In each case use $m=a mod 4$. For each of the eight small right supplies, either $V(p,m,0,r) ≥ k$ or the traversal accepts with the indicated limits, as verified by the computations of Section 9. In the former case use Proposition 9, in the latter Lemma 10. The ordinary solution is available with initially empty helpers. #qed
#br()
== 8.1. Completing the classification
For a small example consider a positive multiple of four. In either orientation the potential reaches two at all small right supplies except $r=0$. For that supply the only possible column size is zero, and $y$ is zero or one. In both cases one exposed empty column has left supply zero and right supply at most one. No move is legal, so target 4 fails. The two instructions are both 64. The minimum length of four ensures that the original list cannot be empty.

#th("Lemma 12.")[
$u(2)=v(2)=5$.
]
*Proof.* For either orientation the graph is a path of seven vertices. By monotonicity a distribution of size below four can be extended to size four. Enumerate nondecreasing quadruples from the seven used labels. In each of the $binom(10,4)=210$ cases per orientation, the recurrence of Lemma 3 fails for at least one target. The direct check uses ordinary edges since movement through an end helper can introduce otherwise unavailable routes. Both placements of size five are in Table 2. #qed

*Proof of Theorem 1.* The empty case follows immediately. For positive lengths below ten, use the singleton and progression rows of Table 4 together with Lemma 12. These lower bounds coincide with Table 1.

For even $n ≥ 10$, the rows beginning at 4 and 10 give excess at least two for both orientations. For odd primed lengths, the rows beginning at 5 and 7 give two and one respectively according to the residue. At the unprimed lengths 11 and 13 use the rows beginning at 11 and 9, respectively, to obtain two. Every larger odd length belongs to one of the two progressions beginning at 15 and 17, which give three. Proposition 6 attains each of these bounds. #qed

#th("Corollary 13.")[
Among lengths $n ≥ 10$, the unprimed prediction in \[2, Conjecture 2.15\] holds exactly when $n$ is neither 11 nor 13. The primed prediction holds throughout its stated range.
]
*Proof.* On odd unprimed lengths the predicted excess is three. At lengths 11 and 13 the true excess is two. All other asserted values follow by direct substitution in Theorem 1. #qed

In particular, the difference $u(n+2)-u(n)$ equals two for every $n ≥ 14$, and $v(n+4)-v(n)$ equals four for every $n ≥ 10$. The starting thresholds cannot be lowered by one, as the values at 13 and 9 show.


#br()
= 9. Computational evidence and audit
== 9.1. Size of the computations
The finite parts of Sections 7 and 8 can be inspected at three levels. The entries of Table 3 specify the potential. The instruction streams suggest how to exclude particular placements. Finally, the checker enumerates the cases and verifies each suggestion. No assumption about the program that discovered the potential or the streams occurs in the theorem.

The counts below come from the independent replay. A parameter case is a choice of the four small parameters in Proposition 9 or a choice of one of the 19 boundary conditions and one of eight small right supplies. A root is an actual initial call to `Visit`. When the bound for an end follows from Proposition 9, the corresponding parameter case needs no call.
#tab(columns:(1fr,auto,auto,auto,auto),align:(left,right,right,right,right),
 [Quantity],[Basic],[Boundary],[Total],[Unit],
 [Parameter cases],[512],[152],[664],[cases],
 [Roots],[512],[26],[538],[calls],
 [All nodes],[37,973],[133,453],[171,426],[calls],
 [Instructions],[97,689],[677,651],[775,340],[tokens],
 [Verified failures],[60,228],[544,224],[604,452],[tests],
 [Maximum depth],[7],[13],[13],[steps],
 [Largest window],[5],[7],[7],[columns])
#note[*Table 5.* Depth counts descents from a root. Repeated tests count separately. Maxima in the total column are taken over the two stages.]

Among the 512 basic roots, 229 consume at least one instruction. Each zero instruction creates one nonroot node, while each positive instruction proves one failure. Thus an internal check on the counts is
$ 775340 = 604452 + 171426 - 538. $
The two long odd unprimed cases alone account for 532,545 instructions. They establish that the two savings at 11 and 13 cannot recur.

== 9.2. Reconstructing the finite assertions
For the basic calculation, loop over $p=0,1$, $m=0,…,3$ and $l,r=0,…,7$. Look up the string indexed by $(p,m,l,r)$ in `Tables.lean`, defaulting to the empty string. Start Section 7.1 with the credit in Proposition 9. For the boundary calculation, use the rows of Table 4 and the corresponding `End` files indexed by orientation and least length. The six claims with zero instructions have empty data. The row-by-row replay is recorded in `replay.csv`.

#br()
= 10. The formal theorem
== 10.1. Relating the graph to the code
The statement on the integer lattice in `AllLengths.lean` is the endpoint of the formalization. In namespace `Grid`, `Can` is an inductive relation on lists of integer pairs. It permits a target already present or a move after permuting the list to bring two copies of one point to the front. The move requires membership of both points in the strip and a unit horizontal or vertical step. The predicate `feasible` requires a valid list of the specified length and reachability of every point from that list. The predicate `minimum7` requires feasibility and the absence of any smaller feasible size.

For the computational proof, `Pebble.lean` uses lists of natural numbers and the adjacency rule of Lemma 2. Its definition `Attains` explicitly disables helpers. A distribution attaining the minimum is represented by the existential witness in `Optimal`.

To pass between these descriptions, map each entry of a list through the bijection of Lemma 2. Mapping preserves membership of the chosen occurrence, length and permutations. Induction on a successful move sequence therefore gives a sequence on the other graph. The inverse map on valid labels gives the reverse implication. This argument is formalized as `Grid.equivalence`. The theorem below is stated in the lattice model.
#alg[```lean
theorem allLengths (p n : Nat) (hp : p < 2) :
    minimum7 p n (cost7 p n)
```]
The definition `cost7` in `Upper.lean` lists lengths below 15, then uses the eventual formula. The two theorems `Grid.unprimedFormula` and `Grid.primedFormula` state Theorem 1 directly for $n ≥ 10$. The theorem `Grid.classification` gives the equivalence in Corollary 13.

== 10.2. Where to inspect the proofs
#tab(columns:(1fr,1.22fr),align:left,
 [Argument],[Principal Lean modules],
 [Coordinates and moves],[`Grid`, `Pebble`, `AllLengths`],
 [Witnesses and overlap],[`Glue`, `Pieces`, `Upper`],
 [Projection and ordering],[`Fold`, `Bridge`, `Finish`],
 [Target failure and caching],[`Search`, `Weight`, `Cache`, `Walk`],
 [Potential and induction],[`Lower`, `Check`, `Tables`, `Basic`],
 [Boundary and short cases],[`End…`, `Direct`, `Final`])
#br()
= 11. Independent verification
== 11.1. Clean Lean build
Extract `Staircase7-Publication.zip` into an empty directory. At the top level there should be a directory `manuscript`, a checksum manifest and the file `Staircase7-All-Lengths.zip`. This second archive contains the Lean sources, certificates, build script and proof guide. Its SHA-256 digest is
#align(center)[#text(size:10pt)[`b366274c3919009b09693c87f884615234cd477190f8993db77717ebf9ea8d7a`]]

Use Lean 4.19.0 with Lake, a C compiler and a POSIX shell. On macOS install the Xcode command line tools. With the #link("https://github.com/leanprover/elan")[elan toolchain manager] available, run the following from the directory containing `SHA256SUMS`.
#alg[```sh
shasum -a 256 -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.19.0
unzip Staircase7-All-Lengths.zip
cd width-seven
lean --version
sh verify.sh
```]
On Linux, `sha256sum -c SHA256SUMS` is an alternative for the first command. Skip the installation command if the pinned toolchain is already on the search path. The build script invokes `lake build AllLengths` and configures the macOS compiler when appropriate. No third-party Lean library, external solver or prior build is required. To rebuild in a previously used directory run `lake clean` first.

== 11.2. Interpreting the result
Check for a zero exit status and the build success message. Compare the final axiom reports to `manuscript/lean-build.log`. Intermediate jobs can appear in a different order. The reports for `Grid.allLengths`, the individual orientations, the two formulas and the classification list the same dependencies.
#alg[```
[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```]
The calculations use `native_decide`. Its reliance on `Lean.ofReduceBool` makes correctness of the native compiler and runtime part of the trust assumptions. A fresh build repeats the computations under those assumptions. The Lean proof establishes that acceptance of the finite checks implies the all-length theorem, including the absence of further exceptions.

#br()
== 11.3. Independent numerical replay
A second implementation in Python uses only the standard library. Starting in the `width-seven` directory reached in Section 11.1, run the following with Python 3.9 or later.
#alg[```sh
cd ..
python3 manuscript/replay.py width-seven > local.csv
diff -u manuscript/replay.csv local.csv
```]
Both commands should succeed and the comparison should produce no output. The CSV contains one header and 664 data rows. Columns give the stage, starting orientation $p$, residue $m$, supplies $L,R$, required excess $k$, least and greatest permitted lengths, number of instructions, number of failures, nodes, depth and maximum interval width. A zero upper limit denotes no length cap.

The replay reconstructs lattice coordinates before forming edges by unit distance. It reads 24 finite placements, including the three overlapping pieces and two additional direct witnesses at lengths 11 and 13. It computes reachability without reading the successful move lists. It also checks all four-pebble bags at length two on each orientation.

For the lower bound the program reads the correction array, starting cases and instruction strings. It computes the two supplies, enumerates row placements and checks each negative target by a separate recursive search. Its ordinary labels begin at zero and its helpers follow the ordinary slots. The replay additionally requires exact consumption of each traversed stream. Lean only needs enough instructions to finish.

The two implementations share the mathematical argument and certificate data. The replay checks the finite calculations. The induction, coordinate equivalence and gluing arguments are verified in Lean. The script reads the source syntax of this release and is intended for the pinned archive.

= 12. Discussion
The excess over length is small, but its dependence on the ends persists. At every sufficiently large odd length the two orientations differ by one or two pebbles. In contrast, the short unprimed pieces of lengths five and seven can each be paired with the same six-column piece at a total excess of two. Lemma 11 shows exactly where this advantage ends.

A natural question is whether the use of residue classes in a cut potential can be justified in advance for other widths. Here the construction supplies a period and the finite inequalities certify it. A theorem guaranteeing such a period for every fixed width would require an argument beyond the particular correction table verified here.
#br()
= Declarations
== Contributions and AI disclosure
Keaton Botha selected the problem and directed the investigation. GPT 6.3 Astra is the credit name chosen by Botha for the AI coauthor. It identifies the contributions of OpenAI’s ChatGPT and Codex systems in this project. These systems contributed substantially to the mathematical discovery, including the search for exceptional lengths, the boundary potential and its proof, the computational checks, the Lean formalization and the preparation of the manuscript.

== Prior work and availability
The question, the proposed formulas and the underlying periodic primed construction are due to Győri, Katona, Papp and Tompkins \[2\]. We credit iimizu \[4\] for the length-11 counterexample and for the use of relaxed intervals to exclude local profiles. The proof here is independent of the verification status of the Lean draft in \[4\]. The length-13 upper bound is an immediate consequence of the previously available pieces.

The accompanying supplement contains the complete formalization, the editable manuscript, the independent replay, reference outputs and a checksum manifest. Section 11 gives the instructions for verification.

= References
#set par(hanging-indent:1.5em,spacing:1em)
\[1\] D. P. Bunde, E. W. Chambers, D. Cranston, K. Milans and D. B. West. Pebbling and optimal pebbling in graphs. _Journal of Graph Theory_ *57* (2008), 215–238. #link("https://doi.org/10.1002/jgt.20278")[doi:10.1002/jgt.20278].

\[2\] E. Győri, G. Y. Katona, L. F. Papp and C. Tompkins. The optimal pebbling number of staircase graphs. _Discrete Mathematics_ *342* (2019), 2148–2157. #link("https://doi.org/10.1016/j.disc.2018.06.042")[doi:10.1016/j.disc.2018.06.042]. Preprint #link("https://arxiv.org/pdf/1611.09686#page=11")[arXiv:1611.09686], 2016.

\[3\] L. F. Papp. #link("https://www.cs.bme.hu/papp_phd_thesis_outline.pdf#page=7")[_Optimal pebbling number of graphs_]. Ph.D. thesis outline, Budapest University of Technology and Economics, 2022, Section 4.

\[4\] iimizu. #link("https://github.com/iimizu/ai-math-results/tree/081c21943da082e82ad87cbbc69c0876baa9e2b9/results/2026-11-27-staircase-s7-11")[Staircase graph $S_(7,11)$ and Conjecture 2.15]. _AI Mathematics Results_, GitHub software and notes, 27 November 2026. #link("https://github.com/iimizu/ai-math-results/releases/tag/v0.1.0")[Release v0.1.0].

\[5\] K. Botha and GPT 6.3 Astra. #link("https://github.com/keaton2000/staircase-pebbling-8/tree/32bc98d57c6de6f0a416b4b073265d9e67a8b10e")[_The optimal pebbling number of width-eight staircase graphs_]. Preprint and Lean formalization, 2026. GitHub revision `32bc98d57c6d`.

