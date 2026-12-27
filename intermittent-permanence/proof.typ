#let title = "Permanence of mass-action systems with intermittent reaction rates"
#let short = [Permanence with intermittent reaction rates]
#set document(title: title, author: ("Theodore J Picou",), date: datetime(year: 2026, month: 12, day: 27))
#set page(paper: "us-letter", margin: (x: 1.02in, top: 0.88in, bottom: 0.88in),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 9pt, fill: rgb("#425966"))
    #smallcaps[Theodore J Picou] #h(1fr) #short
    #v(2pt)
    #line(length: 100%, stroke: 0.45pt + rgb("#96a6ad"))
  ], footer: context align(center, text(size: 10pt, counter(page).display())))
#set text(font: "Libertinus Serif", size: 11.8pt, lang: "en")
#set par(justify: true, leading: 0.70em, spacing: 1.09em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt)
#show heading: set block(above: 1.14em, below: 0.68em)
#show math.equation.where(block: true): set block(above: 0.64em, below: 0.64em)
#let ink = rgb("#174e68")
#show link: set text(fill: ink)
#let result(label, body) = block(inset: (left: 10pt, y: 2pt), stroke: (left: 1.15pt + rgb("#426374")), [*#label* #body])
#let cite(n) = link(label("ref" + str(n)))[#text(fill: ink)[#str(n)]]
#let done = [#h(1fr)$square$]
#let doi(id) = link("https://doi.org/" + id)[doi:#id]
#let oai = "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Uniform-Permanence-in-Weakly-Reversible-Mass-Action-Systems-October-5-2026/"
#let mislan = "https://hexagonmath.org/2610.00321v1"

#align(center)[#text(size: 21pt, weight: "semibold")[Permanence of mass-action systems\ with intermittent reaction rates]\
#v(3pt)
Theodore J Picou\
#text(size: 10.5pt)[26 December 2026 · Revised 27 December 2026]]
#v(6pt)

*Abstract.* We prove permanence for finite conservative weakly reversible mass-action systems. The integral of each rate coefficient over any window of a fixed length lies between two positive constants. Reactions may switch off independently and instantaneous rates may be unbounded. One eventual lower bound works throughout each positive stoichiometric class, with entry times uniform over schedules and compact sets of starts. For bounded rates, averaging the fluxes after a finite delay gives an exact equation with continuous rates in a fixed positive box. A change of time removes the rate caps. Periodic forcing with positive activity on every edge gives a positive periodic solution. Both results extend to conservative endotactic networks. Lean verifies these conclusions, including global existence and uniqueness for each initial value.

= Introduction

Suppose that $A$ converts to $B$ in the morning and $B$ converts back in the afternoon. At each instant the active graph has only one arrow. Over a full day the two reactions form a cycle. Which graph governs whether both concentrations eventually stay away from zero?

Even this pair reveals a difficulty with averaging. Take a day of length two, with each reaction running at unit rate for one unit of time. Normalize the total to one and start with $b(0)=delta$. At noon $b(1)=1-(1-delta) exp(-1)$. The amount converted back in the afternoon is
$ integral_1^2 b(t) dif t = b(1)(1-exp(-1)) >= (1-exp(-1))^2. $
Dividing by the initial concentration $delta$ gives an arbitrarily large number. A calculation that holds the reactants fixed while integrating each rate can therefore miss most of the actual flux.

The same pair illustrates a second difficulty. In any nonempty compact subset of the positive class, choose a point minimizing $a$. In the morning $a(t)=a(0)exp(-t)$ for $0<t<1$, so the trajectory leaves the set immediately. Uniform eventual bounds must allow this loss of forward invariance.

We prove that the graph of available reactions suffices under a quantitative recurrence condition. The key is to wait until each concentration can be compared to its own average over the next window. The waiting time for this comparison stays bounded even as the initial state approaches the boundary.

The averaged state follows an exact mass-action equation with coefficients in a fixed strictly positive box. This brings the problem within reach of a uniform absorption theorem [#cite(5), Theorem 2.2]. A single induction on the species gives the two directions of comparison needed to construct the rates and transfer the lower bound back.

#pagebreak(weak: true)
= The window condition and the theorem

Let $E$ be a finite set of reactions $y_e arrow.r y'_e$ on $d >= 1$ species. Complexes belong to $NN_0^d$. Put $v_e = y'_e - y_e$ and $x^y=product_i x_i^(y_i)$. We study
$ dot(x)(t) = sum_(e in E) k_e (t) x(t)^(y_e) v_e . $ <ode>
The available network is _weakly reversible_ if every edge has a directed path back from its target to its source. It is _conservative_ if some $w>0$ satisfies $w dot v_e=0$ for every edge. Fix $c>0$ and write
$ S = "span"_RR { v_e : e in E }, quad P = (c+S) inter RR_(>0)^d. $
Here and below positivity of a vector is coordinatewise. For solutions in $P$, conservation gives $x_i <= (w dot c)/w_i$.

Fix $tau>0$ and $0<eta_e <= U_e < infinity$. A schedule consists of nonnegative locally integrable functions on forward time satisfying
$ eta_e <= integral_s^(s+tau) k_e (r) dif r <= U_e quad (s >= 0, e in E). $ <windows>
The bounds concern each coefficient, before multiplication by the source monomial. Windows slide continuously, and the active portions of different edges can be disjoint. Rates are Lebesgue densities, with equality understood almost everywhere. A solution is absolutely continuous on each compact time interval and satisfies the equation almost everywhere.

#result("Theorem 1 (integrated rates).", [For a conservative weakly reversible network, every admissible schedule and every $x_0 in P$ give a unique global forward solution from $x_0$, and it stays in $P$. There exists $epsilon>0$ such that for every compact $Q subset.eq P$ there is a finite $T_Q >= 0$ for which
$ x_i (t) >= epsilon quad (x_0 in Q, t >= T_Q, 1 <= i <= d) $
holds for every admissible schedule.])

Both $epsilon$ and $T_Q$ may depend on the network, class and window data. Only $T_Q$ may also depend on $Q$. For instance, take $A+B ⇌ 2B$ with unit rates and total one. Then $b'=b(1-2b)<=b$, so $b(T)<=b(0)exp(T)$. At any proposed common time $T$, taking $b(0)$ small defeats any prescribed positive lower bound.

*Bounded case.* First suppose $0 <= k_e <= M_e$ almost everywhere, with $0 < eta_e <= M_e tau$. Use the lower bound above and take $U_e=M_e tau$. Sections 5–7 prove this case. Section 8 treats the general schedules by changing time. For example, the unit-periodic extension of $t^(-1/2)$ on $0<t<1$, assigned zero at the integers, has integral two over every unit window and has no finite essential upper bound.

*Role of conservation.* With $2A ⇌ 3A$, keep the forward rate one and alternate the reverse rate between zero and one on successive unit intervals, starting at zero. Every two-unit window meets the activity bounds. From $a(0)=2$ we have $a'=a^2$ and blow-up at $t=1/2$. Thus weak reversibility alone cannot ensure global existence here.

#pagebreak(weak: true)
= Prior work and the positive-rate input

*Permanence with varying rates.* Craciun, Nazarov and Pantea [#cite(1), Theorem 6.4] proved permanence for two-species endotactic systems with variable coefficients. Gopalkrishnan, Miller and Shiu [#cite(2), Theorem 1.1] treated strongly endotactic networks through a differential inclusion with a compact positive interval for each coefficient. Boros and Hofbauer [#cite(3), Theorem 4.2] proved a compact absorption result for weakly reversible systems with one linkage class. In their equation (3.1), every coefficient has an instantaneous positive lower bound.

For arbitrary weakly reversible networks, OpenAI [#cite(4), Theorem 1.1] obtained a compact convex invariant absorber for fixed positive rates, even in unbounded classes. The finite affine construction in that work supplies the geometric input to our Lean proof. Mislan [#cite(5), Theorem 2.2] proved uniform absorption for measurable rates in a fixed strictly positive box for ordinary endotactic networks. We use the following consequence.

#result("Proposition 2 (positive rate box).", [Fix a weakly reversible network, a positive class $P$ and a box $product_e [ell_e,b_e]$ with $0<ell_e <= b_e<infinity$. There is a compact convex nonempty $K subset.eq P$, invariant under all measurable schedules in this box. Every compact $Q subset.eq P$ has a common finite entry time into $K$ for all these schedules.])

To see the inclusion in [#cite(5)], recall the definition of endotacticity used there. In every direction $r$, each edge $e$ with $r dot v_e<0$ must have a witness $f$ with $r dot v_f>0$ and $r dot y_f<r dot y_e$. Along a return path from $y'_e$ to $y_e$, the first strictly ascending edge is such a witness. Section 4 proves Proposition 2 directly under this more general condition.

*Intermittent activity.* Chaves [#cite(6), §3.2] allows reactions to disappear in a stability problem for a class of deficiency-zero systems while retaining irreducibility at each instant. In linear consensus theory, Moreau [#cite(7), Theorem 1] uses reachability in a graph built from a time integral of the coupling matrix. Our equation has a different obstacle. An edge can have a large integrated coefficient and carry little mass because one of its inputs is scarce.

Chen, Doty, Reeves and Soloveichik [#cite(8), Definition 4.1] impose a fairness condition on reaction fluxes over sets of infinite measure. In our bounded case each coefficient is at least $eta_e/(2 tau)$ for at least $eta_e/(2 M_e)$ units of time per window, by splitting the integral at that threshold. Thus the flux exceeds or equals $eta_e x^(y_e)/(2 tau)$ on a set of infinite measure for each edge. The lower bound on time spent active can disappear when the caps are removed. Section 9 gives an example.

The contribution here is the passage from a positive box to separate window bounds. We use Proposition 2 only after constructing a new trajectory whose effective rates belong to such a box. The proof does not require a connected active graph at any instant.

#pagebreak(weak: true)
= Uniformity in the positive box

We prove Proposition 2 for ordinary endotactic networks as defined in §3. The compact sets below also give continuation in unbounded classes. An empty network has constant solutions.

*Affine geometry.* For $0<h<1$ write $x=h^p$ on $B_h=[h,h^(-1)]^d$, so $norm(p)_infinity <= 1$. Given a positive tolerance $rho(r)$, [#cite(4), Corollary 2.2] supplies finitely many fixed slopes $r_j$ and offsets $a_j (h)$ such that for small $h$ any branch attaining
$ F_h (x)=min_j (r_j dot x + a_j (h)) quad "at" x=h^p $
has $norm(p-r_j)_infinity < rho(r_j)$. Choose $rho <= 1/2$ so that for every coordinate direction and every source difference $v$, a nonzero $r dot v$ retains its sign and at least half its magnitude at $p$. After choosing the slopes, let $H_0$ be the minimum of $1/2$ and all nonzero values $abs(r_j dot v)/2$. Then $abs(p dot v)>=H_0$ whenever $r_j dot v!=0$ on an active branch. Thus for every active slope $r$,
$ r dot y_e < r dot y_f quad ==> quad x^(y_f) <= h^(H_0) x^(y_e). $

At $c$ we have $norm(p)_infinity < H_0$ for small $h$, so every active slope is zero. The constant branch gives the global maximum $m_h=F_h (c)$. Its plateau $K_h$ is closed and convex. Within $B_h$, each plateau point activates that constant branch and hence lies in $(sqrt(h),1/sqrt(h))^d$. Convexity and $c in K_h$ then exclude points outside $B_h$, since a segment would meet its boundary. The argument at $c$ is uniform on compact positive sets, so each lies in $K_h$ for all sufficiently small $h$.

*Strict drift.* Write $q_e=r dot v_e$ for an active slope. If any $q_e!=0$, there is an ascending edge. Choose one, $f$, minimizing $r dot y_f$ among ascending edges. By endotacticity every descending edge starts strictly higher. Thus its monomial is at most $h^(H_0) x^(y_f)$, and
$ r dot dot(x) >= x^(y_f) (ell_f q_f - h^(H_0) sum_e b_e abs(q_e)) . $
There are finitely many slopes and edges, so choose $0<h_0<1$ making every such bracket positive for $0<h<=h_0$. At fixed $h$, compactness of the closed active sets in $B_h$ and the rate box gives a uniform gap $delta_h>0$ for these slopes. If $r$ annihilates $S$, its branch has the same value throughout $P$ as at $c$, so it cannot be active below $m_h$ there.

*Descent.* Along an absolutely continuous path the finite minimum is absolutely continuous. Almost everywhere its derivative equals that of any active branch, since their difference has a local minimum of zero. This proves invariance of $K_h inter P$ by boundary exclusion. Take $h_n=h_0^(n+1)$. Then $K_(h_(n+1)) subset.eq B_(h_n)$. Invariance at scale $n+1$ keeps the path inside the box at scale $n$. Until it reaches $K_(h_n)$ the minimum increases at speed at least $delta_(h_n)$ almost everywhere. A time budget for this step is
$ 1 + (m_(h_n)-min_(B_(h_n)) F_(h_n))/delta_(h_n) . $
Given $Q$, choose $N$ with $Q subset.eq K_(h_N)$. Summing the budgets for $0<=n<N$ gives a common deadline for $K=K_(h_0) inter P$. #done

#pagebreak(weak: true)
= Three estimates for bounded rates

Take the bounded schedules of §2. No graph hypothesis enters the next estimates. Differential inequalities hold almost everywhere, and their integrated consequences hold at every pair of endpoints. Define
$ B=max{1, max_i (w dot c)/w_i}, quad D=max({1} union {sum_i y_(e,i) : e in E}), $
$ H=(d+1)tau, quad K_0=B^D sum_e M_e norm(v_e)_1 . $
The quantity $K_0$ bounds the loss coefficient of every species. Indeed any edge with $v_(e,i)<0$ has at least one copy of $i$ in its source. On $[0,B]^d$ we can factor out $x_i$ and bound the remaining product by $B^D$.

*Existence and retention.* On bounded sets the polynomial field and its spatial Lipschitz constant have uniform bounds. The integral equation is a contraction on a small closed ball of continuous paths for a short enough interval, giving a unique local absolutely continuous solution. Its increments lie in $S$ by integration. While positive it stays bounded by $B$ and satisfies $dot(x)_i >= -K_0 x_i$ almost everywhere. Hence
$ x_i (r) >= exp(-K_0 (r-s)) x_i (s) quad (0 <= s <= r). $ <retention>
This prevents first contact with zero at a finite time. At any finite maximal endpoint the velocity bound gives a limit, still positive by the same estimate, from which the solution restarts. Thus the solution is global.

*Production in one window.* Say that $e$ produces $i$ if $v_(e,i)>0$. Its net gain is then at least one. Keep this term in the loss estimate. For $s<=r<=s+tau$, retention applied to all its inputs yields
$ dot(x)_i (r) + K_0 x_i (r) >= k_e (r)x(r)^(y_e)
  >= k_e (r) exp(-D K_0 tau) x(s)^(y_e) . $
Multiplication by $exp(K_0 (r-s))$ and integration give
$ x_i (s+tau) >= eta_e exp(-(D+1) K_0 tau) x(s)^(y_e). $

*Growth of a group.* For a set $J$ of species put $W_J=sum_(i in J) x_i$. On $I=[s,s+H]$ suppose every edge producing a member of $J$ with no input in $J$ has source monomial bounded by $L>=0$. Every other producer uses a factor $x_j <= W_J$ with $j in J$. Its monomial is at most $B^D W_J$. Each edge contributes at most $M_e norm(v_e)_1$ times its monomial to the positive part of the group drift. Summing and integrating gives
$ W'_J <= K_0 (W_J+L), quad W_J (r) <= exp(K_0 H)(W_J (s)+L) quad (r in I). $
This estimate allows production cycles entirely within $J$.

Enlarge $G>=1$ to dominate $exp(K_0 H)$ and every $exp((D+1)K_0 tau)/eta_e$. Then for $r in I$, and in the middle inequality for every producer of $i$, we have
$ x_i (s)<=G x_i (r), quad x(s)^(y_e)<=G x_i (s+tau), quad W_J (r)<=G(W_J (s)+L). $ <three>

#pagebreak(weak: true)
= Delayed comparison

The group estimate turns control of production from outside a set into control of one more species. Choosing that species at the end of a window avoids having to predict which incoming reaction will dominate.

#result("Lemma 3 (comparison after a finite delay).", [There is $R>=1$, depending only on the fixed data, such that for every bounded schedule in §2 and every start in $P$,
$ x_i (r) <= R x_i (u) quad (t>=d tau, quad r,u in [t,t+tau], quad 1<=i<=d). $
The same assertion holds for any positive solution bounded by a prescribed $B>=1$, with constants chosen for that bound.])

_Proof._ Fix $s>=0$. Keep the entire interval $I=[s,s+(d+1)tau]$ fixed and write $t_n=s+n tau$. After $n$ steps we will have a remaining set $J$ of size $d-n$ and a constant $C_n>=1$ with
$ x_i (r)<=C_n x_i (t_n) quad (i in.not J, r in I). $ <induct>
The set may depend on $s$ and the solution. The constant is independent of both. Start with all species remaining and $C_0=1$.

If $n<d$, choose $j in J$ maximizing $x_j (t_(n+1))$ over $J$, and call this value $m$. Retention gives $W_J (s)<=d G m$. Consider any edge $e$ producing a species $i in J$ without using a species of $J$. Every input is already controlled. For every $r in I$,
$ x(r)^(y_e) <= C_n^D x(t_n)^(y_e)
  <= C_n^D G x_i (t_(n+1)) <= C_n^D G m. $
The first inequality uses the induction hypothesis. The second uses one full window of production beginning at $t_n$. This is the step where the lower integral bound enters.

We can therefore take $L=C_n^D G m$ in the group estimate. In particular,
$ x_j (r) <= W_J (r) <= G (d G + C_n^D G)m quad (r in I). $
Remove $j$ from $J$. For each previously controlled species, retention gives $x_i (t_n)<=G x_i (t_(n+1))$. Thus the induction continues with
$ C_(n+1) = max{C_n G, G (d G+C_n^D G)}. $

At step $d$ no species remain. For $r,u in [t_d,t_d+tau]$, use the conclusion at $t_d$ and retention from $t_d$ to $u$ to obtain
$ x_i (r)<= C_d x_i (t_d) <= C_d G x_i (u). $
Take $s=t-d tau$ and $R=C_d G$. #done

*What the delay controls.* Lemma 3 gives a bound on variation relative to the concentration itself. An entire window may still be very close to the boundary. Entry into a fixed interior region takes a separate argument, and the delay here need not be optimal.

#pagebreak(weak: true)
= Averaging the fluxes

The graph condition will enter through Proposition 2. Fix the constants of Lemma 3, set $h=d tau$, and for $t>=0$ write $a=h+t$ and $I_t=[a,a+tau]$. Define
$ z(t)=1/tau integral_(I_t) x(r) dif r, quad
  hat(k)_e (t)=(integral_(I_t) k_e (r)x(r)^(y_e) dif r)/(tau z(t)^(y_e)). $ <average>
Thus we average each edge's actual flux and divide by the source monomial evaluated at the averaged state. The order of these operations matters.

#result("Lemma 4 (exact averaged equation).", [The path $z$ takes values in $P$. It satisfies the same mass-action equation with continuous rate coefficients $hat(k)_e$ in the fixed positive box
$ eta_e/(tau R^(D_e)) <= hat(k)_e (t) <= M_e R^(D_e), quad D_e=sum_i y_(e,i). $])

_Proof._ The integral of $x-c$ belongs to $S$ and all averaged coordinates are strictly positive. For every $r in I_t$, integrate the two directions of Lemma 3 against the other time in the window. This gives
$ R^(-1) z_i (t) <= x_i (r) <= R z_i (t). $
Raising these inequalities to the source multiplicities and multiplying compares the monomials by $R^(D_e)$ in both directions. Integrating against $k_e (r)>=0$ proves the claimed bounds.

The numerator defining $hat(k)_e$ is a difference of values of an absolutely continuous primitive on each finite interval. Its denominator is continuous and positive. Finally, continuity of $x$ and the integral equation give
$ dot(z)(t) = (x(a+tau)-x(a))/tau
    = sum_(e in E) hat(k)_e (t) z(t)^(y_e) v_e . $
At zero this is a right derivative. The formula avoids evaluating rates at endpoints. #done

*Completion of the bounded case.* Apply Proposition 2 to this box. Let $epsilon_star$ be the minimum over all coordinates on its compact absorber. Put $epsilon=epsilon_star/R$ before choosing the compact set of starts $Q$.

For nonempty $Q$, let $delta=min_(x in Q,i) x_i>0$. Retention and comparison at the left endpoint show that every possible $z(0)$ lies in the same compact set
$ Q_star=(c+S) inter [delta/(G R), R B]^d subset.eq P . $
Indeed $x_i (0)<=G x_i (h)<=G R z_i (0)$. The effective rates depend on the individual solution, but Proposition 2 supplies one entry time $T_star$ for *all* schedules in their box and all starts in $Q_star$. For $t>=T_star$,
$ x_i (h+t)>=frac(z_i (t),R) >= epsilon . $
Hence $T_Q=h+T_star$ works. For empty $Q$ take zero. #done

#pagebreak(weak: true)
= Removing the instantaneous upper bounds

It remains to prove Theorem 1 for general window data. A large coefficient may deliver nearly all its activity in a very short time. Measure time by the sum of elapsed time and the activities delivered so far, using fixed units throughout. Put
$ p_e (t)=integral_0^t k_e (r) dif r, quad u(t)=t+sum_e p_e (t), quad W=tau+sum_e U_e. $
The map $u$ is a locally absolutely continuous increasing bijection of $[0,infinity)$ onto itself. Its increments dominate both elapsed time and every increment of $p_e$. In particular $u^(-1)$ is 1-Lipschitz.

*The new schedules.* Let $f_e=p_e compose u^(-1)$. Each $f_e$ is nondecreasing and 1-Lipschitz. Define $tilde(k)_e=f'_e$ where the derivative exists and zero elsewhere. These measurable rates belong to $[0,1]$. Given $s>=0$, put $a=u^(-1)(s)$. Then $u(a+tau)<=s+W$. Consequently
$ integral_s^(s+W) tilde(k)_e (r) dif r = f_e (s+W)-f_e (s)
   >= p_e (a+tau)-p_e (a) >= eta_e. $
Thus the bounded theorem applies with caps one and window length $W$, common to all original schedules.

*Pulling the solution back.* The preimage under $u$ of any null set is null, since it is the image of that set under the Lipschitz inverse. Differentiating $p_e=f_e compose u$ therefore gives
$ k_e (t) = u'(t) tilde(k)_e (u(t)) quad "for almost every" t. $
Let $Y$ be the bounded-rate solution from $x_0$ with the new rates. On compact intervals $Y$ is Lipschitz, since it is absolutely continuous with essentially bounded velocity. Hence $x=Y compose u$ is locally absolutely continuous. Both the exceptional times for the new ODE and the times where $Y$ is not differentiable form null sets in the new variable. Their preimages are null, so we may apply the chain rule almost everywhere in original time. Linearity of the field in the coefficients gives
$ dot(x)(t)=u'(t) sum_e tilde(k)_e (u(t)) Y(u(t))^(y_e) v_e
   = sum_e k_e (t)x(t)^(y_e) v_e. $
This constructs a global positive solution in $P$.

*Uniqueness and the deadline.* On any finite interval, the images of two solutions from the same start lie in a common ball. On this ball the polynomial field for coefficients in $[0,1]^E$ has a common spatial Lipschitz constant $L$. For their squared Euclidean distance $D(t)$ we have $D'<=2L u' D$ almost everywhere. The absolutely continuous product $exp(-2L u)D$ is nonincreasing and starts at zero, so the paths agree. Finally $u(t)>=t$. The bounded theorem chooses its floor and deadline before the transformed schedule is given. Since $W$ is fixed, both work unchanged in original time. This proves Theorem 1. #done

#pagebreak(weak: true)
= Examples and consequences

*A cycle of four complexes.* Consider
$ 2A+B arrow.r 2B+C arrow.r 2C+D arrow.r 2D+A arrow.r 2A+B . $
Each reaction conserves total mass. The first three reaction vectors restricted to the first three coordinates form the columns of
$ mat(-2,0,1; 1,-2,0; 1,1,-2), quad "with determinant" -5. $
The unit-mass class is the open simplex, with one floor for all starts by Theorem 1.

In each unit period run the arrows in reverse order, each alone at rate one for a quarter. Each has activity $1/4$ in every unit window. Start at $(1/2-r,1/2-r,r,r)$, $0<r<1/4$. Until time $3/4$ the first arrow is off, so $(C+D)'<=2(C+D)$ by the unit mass bound. In the last slot $D$ is constant. Thus $D(1)<=2r exp(3/2)$. By §5, production through the first arrow bounds $C(1)$ below independently of $r$, and retention does the same for $B(1)$. Production through the second arrow then bounds $D(2)$ away from zero. Hence $D(2)/D(1)$ is unbounded. One preliminary window need not suffice in Lemma 3.

*Short pulses.* On $A ⇌ B$ from $(1,1)$ set both rates to $2^n$ on #box[$[n,n+2^(-n))$] for integers $n>=1$ and zero elsewhere. Every two-unit window contains a full pulse and meets at most three. Activity lies between one and three, yet the active set has measure one. The state is constant, so both reactions are always applicable and the flux requirement of [#cite(8)] fails. Conversely, unit pulses on #box[$[n^2,n^2+1)$] give a fair constant trajectory with arbitrarily long gaps.

#result("Corollary 5 (periodic forcing).", [Suppose the network is conservative and weakly reversible. For $T>0$ let the measurable rates be nonnegative and $T$-periodic almost everywhere. If #box[$0< m_e = integral_0^T k_e < infinity$] for every edge, each positive class has a solution with #box[$x(t+T)=x(t)$] for all $t>=0$.])

_Proof._ Every length-$T$ window has totals $m_e$. Fix the clock $u$ of §8 with #box[$W=u(T)=T+sum_e m_e$]. Add #box[$delta in [0,1]$] to each transformed rate. In original time this gives the periodic rates #box[$k_e+delta u'$] with totals #box[$m_e+delta W$].

Let $F(delta,z)$ be the endpoint from $z in P$ at clock time $W$. The shifted rates lie in $[0,2]$, so the field is uniformly Lipschitz in state and shift on the bounded class. Grönwall's inequality gives joint continuity of $F$. For $delta>0$ the box $[delta,2]^E$ gives a compact convex invariant set by Proposition 2. Brouwer's theorem gives a fixed point on that set. In original time the solution returns at $T$ and hence is periodic by uniqueness.

Theorem 1 with bounds $m_e$ and $m_e+W$ gives a common eventual floor. Each fixed point recurs after entry, so all lie in one compact subset of $P$ by conservation. The closed set of fixed pairs in the product of $[0,1]$ with this compact set projects onto a closed set containing $(0,1]$, hence also zero. The resulting fixed point gives the desired periodic solution. #done

#pagebreak(weak: true)
= Scope and verification

*Ordinary endotactic networks.* Theorem 1 and Corollary 5 hold for conservative endotactic networks with integer complexes. The graph condition enters through Proposition 2, proved in §4 under exactly this hypothesis. Integer inputs allow the factorization in §5. For example, #box[$2A arrow.r A+B arrow.l 2B$] has no return path. In directions separating $A$ and $B$, the lower source ascends and the higher descends. Corollary 5 asserts existence, without claiming attraction, uniqueness of the orbit or minimal period $T$.

*Formal verification.* The #link("https://github.com/tpicou/publicMaths/tree/main/intermittent-permanence")[standalone Lean 4.34.1 project] uses the affine construction of [#cite(4)]. For Brouwer's theorem it adapts the #link("https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c")[cubical proof by harfe] and uses nearest-point projection to handle lower-dimensional convex sets.

#block(breakable: false)[
#set text(size: 10.35pt)
#table(columns: (1fr, 1.8fr), inset: (x: 5pt, y: 3pt), stroke: none,
  table.hline(stroke: 0.6pt + ink),
  [*Statement*], [*Lean declaration in #raw("Maths.Reaction")*],
  table.hline(stroke: 0.35pt + ink),
  [Theorem 1], [#raw("weaklyReversible_integrated_permanence")],
  [Proposition 2, extended], [#raw("endotactic_measurable_common_absorber")],
  [Lemmas 3 and 4], [#raw("window_comparison"), #raw("window_average_exact")],
  [Change of time], [#raw("activity_clock"), #raw("activity_pullback"), #raw("activity_unique")],
  [Corollary 5], [#raw("weaklyReversible_periodic_solution")],
  [Endotactic extensions], [#raw("endotactic_integrated_permanence"), #raw("endotactic_periodic_solution")],
  table.hline(stroke: 0.6pt + ink),
)]
#raw("ReadIntermittent.lean") checks Theorem 1 with closed windows. The examples in #raw("replay.lean") and its imports include the switching pair, the entry-time obstruction and the pulse estimates of §9. The audit of 1,426 declarations, including 1,092 theorems, found only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). All 83 modules passed kernel replay. A separate replay from an empty kernel included the imported libraries.

#text(size: 10.4pt)[*Use of computational tools.* Theodore J Picou directed the project. OpenAI Codex agents developed the arguments, wrote and checked the Lean proofs, tested examples and drafted the manuscript.]

#heading(numbering: none)[References]
#block[
#set text(size: 10.1pt)
#set par(leading: 0.5em, spacing: 0.72em, justify: false, hanging-indent: 1.38em)
[1] G. Craciun, F. Nazarov and C. Pantea. #link("https://arxiv.org/pdf/1010.3050v2#page=17")[Persistence and permanence of mass-action and power-law dynamical systems]. _SIAM J. Appl. Math._ 73 (2013), 305–329. #doi("10.1137/100812355"). <ref1>

[2] M. Gopalkrishnan, E. Miller and A. Shiu. #link("https://arxiv.org/pdf/1305.5303#page=3")[A geometric approach to the global attractor conjecture]. _SIAM J. Appl. Dyn. Syst._ 13 (2014), 758–797. #doi("10.1137/130928170"). <ref2>

[3] B. Boros and J. Hofbauer. #link("https://arxiv.org/pdf/1903.03071#page=3")[Permanence of weakly reversible mass-action systems with a single linkage class]. _SIAM J. Appl. Dyn. Syst._ 19 (2020), 352–365. #doi("10.1137/19M1248431"). <ref3>

[4] OpenAI. #link(oai + "permanence.pdf")[Uniform permanence in weakly reversible mass-action systems]. Preprint, 5 October 2026. #link(oai + "build/sections/affine.tex")[§2] and #link(oai + "build/sections/trapping.tex")[§3]. <ref4>

[5] M. Mislan. #link(mislan)[Endotactic permanence and quantitative recovery with vanishing reverse rates]. Hexagon 2610.00321v1, 20 October 2026. #link("https://hexagonmath.org/pdf/2610.00321v1#page=4")[Theorem 2.2]. <ref5>

[6] M. Chaves. #link("https://www-sop.inria.fr/members/Madalena.Chaves/artigos/chaves-SIAM2005.pdf#page=10")[Input-to-state stability of rate-controlled biochemical networks]. _SIAM J. Control Optim._ 44 (2005), 704–727. #doi("10.1137/S0363012903437964"). <ref6>

[7] L. Moreau. #link("https://arxiv.org/abs/math/0409010")[Stability of continuous-time distributed consensus algorithms]. _Proc. 43rd IEEE Conference on Decision and Control_ (2004), 3998–4003. #doi("10.1109/CDC.2004.1429377"). <ref7>

[8] H.-L. Chen, D. Doty, W. Reeves and D. Soloveichik. #link("https://arxiv.org/pdf/2107.13681v3#page=23")[Rate-independent computation in continuous chemical reaction networks]. _J. ACM_ 70 (2023), article 22. #doi("10.1145/3590776"). <ref8>
]
