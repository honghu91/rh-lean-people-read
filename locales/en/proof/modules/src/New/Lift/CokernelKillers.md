# Cokernel annihilators for crystalline extensions

Write $A_{\inf}$ for the integral period ring, $\mathfrak S$ for the chart's coefficient ring, $z$ for its parameter, and $E$ for its Eisenstein element. We seek an explicit scalar that multiplies every constant of every letter in the trivial quotient into the image of the extension lattice at the required Hodge depth.

### L17 Lift.IsInJumpWindow

Each element of the finite jump set $U$ must lie in the central window $[-\eta,\eta]$ or the distant window $\epsilon[b,b+W]$. The unit $\epsilon$ of the integer ring is $1$ or $-1$. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=18#L17)

### L23 Lift.raisedAtE

Let $E_a=\varphi^a(E)$. At $E_0=E$ require the exponent $t-u$. At $E_a$ for $a>0$, keep the exponent $-u$. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=23#L23)

### L27 Lift.twoWindows

The set $\operatorname{twoWindows}(n,c)$ is the union of the two closed integer intervals $[-n,n]$ and $[c-n,c+n]$. An integer in the overlap occurs once. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=27#L27)

### L30 Lift.NoMultipleNear

Among the integers at distance at most $n$ from one of $0,b,-b$, the only allowed multiple of $p$ is $0$. Since the integer valuation uses $v_p(0)=0$, all valuation terms in these three windows vanish. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=30#L30)

### L32 Lift.sum_twoWindows_le

Suppose $n\le pm$ and $|c|+n\le H$. The union has at most $4n+2$ integers, so the constant term $d$ contributes at most $(4n+2)d$. A nonzero valuation term comes from a nonzero multiple $pk$. Write $c$ as $pq+r$ with $0\le r<p$. If $pk\in[c-n,c+n]$, then $k\in[q-m,q+m]$ because the given bounds on the remainder leave no additional integer at either end. If $pk\in[-n,n]$, then $k\in[-m,m]$. Thus there are at most $4m+2$ terms with nonzero valuation. Each satisfies $p^{v_p(pk)}\le |pk|\le H$, so the sum is at most

$$
(4m+2)\lfloor\log_p H\rfloor+(4n+2)d .
$$

[Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=38#L32)

### L46 Lift.KummerChart.JumpLattice.tau_pow_smul_mem_ainfLattice_of_chi

Suppose the representation acts by $\chi^c$ and $x$ lies in the module for letter $i$ with the standard exponents at level zero. The standard-exponent criterion gives $x\in N_{\inf}$, where $N_{\inf}$ is the extension of the Breuil–Kisin module to $A_{\inf}$. The absolute values of its jumps are at most $c$. The frame theorem gives $\tau^h N_{\inf}\subseteq A_{\inf}\otimes L$ for the least bound $h$ on the absolute values of the jumps. Since $h\le c$, multiplying by $\tau^{c-h}$ puts $\tau^c x$ in the integral lattice. [Lean source · Return to the integral lattice](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=51#L46) · [Frame theorem](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean#l52-liftkummerchartjumplatticeframe_theorem)

### L57 Lift.KummerChart.PairingSide.constantAt

For $c\in C$, project $1\otimes c$ to letter $i$. Write the resulting constant as $y_i(c)$. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=58#L57)

### L62 Lift.KummerChart.PairingSide.liftIdeal

Let $M_{l,i}$ be the module of the extension at letter $i$ with the standard exponents of level $l$. Let $q$ be projection to the trivial quotient and let $C_{\inf,i}$ be the letter part of $A_{\inf}\otimes C$. Define

$$
J_{l,i}(r)=(r)+\{s\in A_{\inf}:s C_{\inf,i}\subseteq q(M_{l,i})\}.
$$

The second ideal on the right consists of the scalars multiplying the integral letter lattice into the image of the lifts. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=64#L62)

### L68 Lift.KummerChart.PairingSide.KillsCokernel

At letter $i$ the condition is $p^\kappa E^s\in J_{0,i}(0)$. Multiplication by this scalar carries every element of the trivial quotient's letter lattice into the image of lifts with the standard exponents at level zero. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=68#L68)

### L73 Lift.KummerChart.PairingSide.mem_liftIdeal_iff

Membership $s\in J_{l,i}(r)$ is equivalent to the existence of one $t\in A_{\inf}$ such that for every $c\in C$ the element $(s-rt)y_i(c)$ lifts in $M_{l,i}$. The first ideal in the sum contributes $rt$. The remaining term is a multiplier precisely when it carries all the generators $y_i(c)$ into the image. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=76#L73)

### L78 Lift.KummerChart.PairingSide.p_pow_mem_liftIdeal_self

The power $p^\kappa$ lies in the first summand $(p^\kappa)$, so it lies in the lifting ideal modulo $p^\kappa$ at every level and letter. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=79#L78)

### L84 Lift.KummerChart.PairingSide.phi_pow_smul_constantAt

Frobenius fixes $1\otimes c$ and transports the Teichmüller label defining the projector to the next letter. Thus $\varphi^l y_i(c)=y_{\operatorname{Frob}^l i}(c)$. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=85#L84)

### L87 Lift.KummerChart.PairingSide.mul_E_pow_mem_liftIdeal_one

Suppose $s\in J_{0,i}(r)$ and every jump $u\le n$ at letter $i$. Choose a vector $x$ lifting $(s-rt)y_i(c)$. Multiplication by $E^n$ increases the depth by $n$ at $E$ alone, where the exponent goes from $-u$ to $n-u\ge0$. The higher exponents are unchanged. This is a lift at level $1$. Its image in the trivial quotient is $(sE^n-r tE^n)y_i(c)$, so $sE^n\in J_{1,i}(r)$. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=90#L87)

### L95 Lift.KummerChart.PairingSide.liftIdeal_le_of_p_pow_mem

Put $J=J_{l,i}(0)$. If $p^c\in J+(p^{c+1})$, the image of the ideal $(p^c)$ in $A_{\inf}/J$ equals its multiple by $p$. This image is cyclic, and $p$ lies in the Jacobson radical of $A_{\inf}$. Nakayama's lemma makes the image zero, giving $(p^c)\subseteq J$. Hence $J_{l,i}(p^{c+1})\subseteq J$, so the multipliers obtained modulo $p^{c+1}$ give exact lifts. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=99#L95)

### L101 Lift.KummerChart.PairingSide.constantAt_mem_locLetterPart

In the trivial representation $1\otimes c$ belongs to the integral period lattice. Its values under equivariant forms are fixed by the chart's subgroup and hence lie in the corresponding value field. The letter projection theorem puts its projection to $i$ in the local Breuil–Kisin lattice with the standard exponents of every level. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=104#L101)

### L106 Lift.KummerChart.PairingSide.phi_pow_mem_liftIdeal_iff

The map $\varphi^l$ is invertible on the ambient period ring and module. It takes the module with the standard exponents at level zero to the one at level $l$ and letter $\operatorname{Frob}^l i$. It commutes with quotient projection and takes $y_i(c)$ to $y_{\operatorname{Frob}^l i}(c)$. Apply $\varphi^l$ or $\varphi^{-l}$ to the lifting equality, keeping the integer modulus $r$ fixed. This gives

$$
s\in J_{0,i}(r)\quad\Longleftrightarrow\quad
\varphi^l(s)\in J_{l,\operatorname{Frob}^l i}(r).
$$

[Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=111#L106)

### L113 Lift.KummerChart.PairingSide.p_pow_mul_z_pow_mem_liftIdeal_iff

Set $l=1$ in the preceding equivalence. Since $\varphi(p)=p$ and $\varphi(z)=z^p$, the multiplier $p^cz^a$ corresponds to $p^cz^{pa}$, with letter $i$ taken to $\operatorname{Frob}i$. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=115#L113)

### L120 Lift.KummerChart.PairingSide.exists_lift_of_mem_liftIdeal

Suppose $f\in\mathfrak S$ and $f\in J_{l,i}(r)$. Choose $t_0\in A_{\inf}$ so that $f-rt_0$ is a multiplier. A local letter point $y$ of the trivial quotient is integral. All jumps are zero, so the power $\tau^h$ in the integral lattice comparison can be $\tau^0$. Thus $(f-rt_0)y$ has a period lift $x$ with the standard exponents. The $\mathfrak S$-linear coordinate retraction sends $x$ back to the local lattice. It preserves the letter and exponents and commutes with projection $q$. The retraction sends $a y$ to $\lambda_0(a)y$, with $\lambda_0$ the identity on $\mathfrak S$. Hence the retracted lift has image $(f-r\lambda_0(t_0))y$. [Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=127#L120)

### L132 Lift.KummerChart.PairingSide.mem_liftIdeal_of_derivation

Assume $f\in\mathfrak S\cap J_{1,i}(r)$ and $z\tau E(s+\beta f)=\alpha(gf-f)$. First use the coordinate retraction to take $t\in\mathfrak S$ and a local lift $x$ of $(f-rt)y_i(c)$ for each constant $y_i(c)$. Write $gt-t=z\tau E v$. The element $y_i(c)$ is fixed by the chart subgroup, so on the quotient $g-1$ acts on the scalar alone.

At $E$ the standard exponent of $x$ is $0$, and its equivariant values lie in the local value field of the chart. On that field $g-1$ raises Hodge depth by one, using $E\mid ga-a$ for chart coefficients. At the other levels the action preserves the required exponents. The local difference also contains a factor $z\tau$, so $(gx-x)/(z\tau E)$ still satisfies the standard exponents of level $1$. Thus the element of the same module

$$
\alpha\,\frac{gx-x}{z\tau E}-\beta x
$$

projects to $(s-r(\alpha v-\beta t))y_i(c)$. This holds for every $c$, so the lifting ideal criterion gives $s\in J_{1,i}(r)$. [Lean source · Compute the difference and its quotient projection](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=144#L132)

### L149 Lift.KummerChart.PairingSide.mem_liftIdeal_zero_of_mem_one

Start with $p^c z^n\in J_{1,\operatorname{Frob}i}(r)$. If $n>pa$, take a chart element with $gz/z=[\epsilon]$. For $f=p^c z^n$ we have $gf-f=f([\epsilon]^n-1)$. The lifting-the-exponent lemma expresses $\alpha([\epsilon]^n-1)$ as $\tau E(p^{v_p(n)}+\beta z)$. Multiplying by $p^c z^{n-1}$ gives the difference criterion for $p^{c+v_p(n)}z^{n-1}$ to lie in the same lifting ideal. Iterate until the degree reaches $pa$, at a total extra $p$ cost of $v_p(n!)-v_p((pa)!)$. Pull back by Frobenius to a level-zero multiplier of $z^a$. The condition $c+v_p(n!)\le\kappa+v_p((pa)!)$ allows its $p$ exponent to be raised to $\kappa$. [Lean source · Lower the degree in $z$](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=157#L149) · [Lifting-the-exponent lemma](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean#l34-liftchartassociated_e_mul_tau_mu "Starts at the first subsection for these definitions or lemmas")

### L162 Lift.KummerChart.PairingSide.mem_liftIdeal_of_mul_E_pow

Suppose $f=p^cz^a E^n\in J_{1,i}(r)$ with $n>0$. The depth step provides $gE=\omega E$, $\omega^n-1=z\tau X$, and $\upsilon X=p^{v_p(n)+d}+Eb_0$, where $d$ is the chart's bound for divisibility of the derivative. Also $gz/z=1+\tau Ev$. Write $(gz/z)^a-1=\tau Ev\,t$. Substitution into $gf-f$ gives

$$
\frac{z\upsilon(gf-f)}{z\tau E}
=p^{c+v_p(n)+d}z^{a+1}E^{n-1}
+(zb_0+\upsilon vt\,\omega^n)f.
$$

The difference criterion puts the first term in the lifting ideal. Repeating $n$ times increases the $z$ exponent by $n$ and the $p$ exponent by $dn+\sum_{j=1}^n v_p(j)=dn+v_p(n!)$. Multiply by additional powers of $p,z$ to obtain any $p^bz^\kappa$ with $b\ge c+dn+v_p(n!)$ and $\kappa\ge a+n$. [Lean source · Remove the factors of $E$ one at a time](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=174#L162) · [Depth step lemma](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l32-liftkummerchartexists_depth_step)

### L178 Lift.KummerChart.PairingSide.exists_z_pow_mem_liftIdeal

Suppose all allowed jumps are $\le n$. Fix $\kappa$ and set $J=\bigcap_i J_{0,i}(p^\kappa)$. The frame theorem puts $\tau^h(1\otimes(0,c))$ in the level-zero period lattice with $h$ depending only on the jump bound of the extension. After letter projection this gives $\tau^h\in J$. Also $p^\kappa\in J$. The chart parameter $z$ is a nonunit and $p\nmid\tau$, so $z$ belongs to the radical of $(p,\tau)$ and therefore to the radical of $J$. Choose the least $a\ge0$ with $z^a\in J$. [Lean source · Existence of a least degree](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=183#L176)

At every letter $z^aE^n\in J_{1,i}(p^\kappa)$. Using $z^e\in(E,p)$ and $(E,p)^{n+\kappa}\subseteq(E^n,p^\kappa)$ gives $z^{a+e(n+\kappa)}$ in every level-$1$ ideal. Put $q=\lfloor(a+e(n+\kappa))/p\rfloor$. There is no multiple of $p$ strictly above $pq$ through $a+e(n+\kappa)$, so lowering the degree in $z$ to $pq$ costs no extra factor of $p$. Pull back by Frobenius to obtain $z^q\in J$. Minimality gives $a\le q$, or $(p-1)a\le e(n+\kappa)$. [Lean source · The least degree satisfies the claimed bound](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=188#L184)

[Lean source](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=188#L178)

### L192 Lift.KummerChart.PairingSide.killsCokernel_of_isUnramified

In the unramified case $E=z+p$ and $e=1$. Put $A=s+t$ and assume $p\ge5$ and all jumps are $\le(p-3)A$. Apply the preceding result with modulus $p^{A+1}$ to obtain $z^b\in J_{0,i}(p^{A+1})$ and

$$
(p-1)b\le (p-2)A+1.
$$

Legendre's formula gives $(p-1)v_p(b!)\le b$. Combining this with the bound above yields $(p-2)(b+v_p(b!))<(p-2)(A+1)$, and integrality gives $b+v_p(b!)\le A$. For any $0\le j\le t$, send $z^{\max(b,j)}$ to level $1$ by Frobenius, then lower the degree to $pj$. The $p$ cost is zero when $j\ge b$. For $j<b$ it is bounded by

$$
v_p((pb)!)-v_p((pj)!)=b+v_p(b!)-j-v_p(j!)\le A-j
$$

Pulling back gives $p^{A-j}z^j\in J_{0,i}(p^{A+1})$. The instance $j=0$ lets us remove the modulus by Nakayama. Expand $p^sE^t=p^s(z+p)^t$. Every term is an integer multiple of one of these multipliers, so $p^sE^t\in J_{0,i}(0)$. [Lean source · Cokernel bound for an unramified chart](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=202#L190)
