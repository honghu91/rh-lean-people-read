# 温和惯性的单位根描述

### L18 valuation_smul_div_sub_one_lt_one

因 $s$ 在惯性群中，$s(w)$ 与 $w$ 的差在极大理想中。由 $A(w)=1$，$w$ 非零且除以它保持赋值，故 $A(s(w)/w-1)<1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=19#L18)

### L25 inertia_fixes_root_of_unit

由 $w^n=u$、$A(u)=1$ 和 $n\ne0$，有 $A(w)=1$。又 $s(u)=u$，所以 $s(w)/w$ 为 $n$ 次单位根。由 L18 它约化为 $1$。由于 $A(n)=1$，`eq_of_val_sub_lt_one` 给出这个 $n$ 次单位根就是 $1$，故 $s(w)=w$。 [约化为一的驯单位根](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l40-eq_of_val_sub_lt_one) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=27#L25)

### L32 ne_zero_of_tame_root

由 $A(n)=1$ 得 $n\ne0$。若 $y=0$，则 $y^n=0$，而底域元素 $\pi$ 是单位群中的非零元素，其域嵌入像也非零，矛盾。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=33#L32)

### L35 smul_root_eq_ratio_mul

由 L32，$b,y$ 非零。由 $y^n=b^n=\pi$ 得 $(y/b)^n=1$。L25 说明惯性 $s$ 固定 $y/b$，即 $s(y)/s(b)=y/b$，重排给出 $s(b)=(s(y)/y)b$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=37#L35)

### L39 inertia_pow_smul_div

令 $u=s(y)/y$。$s^i(y)$ 始终是 $\pi$ 的一个 $n$ 次根，因为 $s$ 固定底域。在 L35 取 $b=s^i(y)$，得 $s^{i+1}(y)=u\,s^i(y)$。以 $s^0(y)=y$ 为起点归纳，并除以 $y$，得到 $s^i(y)/y=u^i$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=42#L39)

### L49 IsLocalGalois.exists_valuation_pow_inertia_index

取 $y$ 在惯性群 $I$ 下的不同共轭之积 $c$。它非零且固定于 $I$。由 `exists_val_eq_pow_index`，$A(c)=A(y)^{[I:\mathrm{Stab}(y)]}$。由 `IsLocalGalois.exists_ordRat_eq_intCast`，$c$ 的规范化次数是某个整数 $d$。于是 $A(c)=A(\pi)^d$，得所求。 [轨道积的赋值](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l34-exists_val_eq_pow_index) · [惯性不动元的次数为整数](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean#l53-islocalgaloisexists_ordrat_eq_intcast) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=54#L49)

### L58 exists_inertia_smul_eq_of_orbit_subset

由 $A(x)^n=A(\pi)$ 且 $0<A(\pi)<1$，得 $x\ne0$、$A(x)\ne1$ 及 $n>0$。设 $h$ 是 $x$ 的惯性轨道大小，等于惯性稳定子指数，故 $h>0$。L49 给出 $A(x)^h=A(\pi)^d=A(x)^{nd}$。由整数幂在该非零且不同于 $1$ 的值上单射，$h=nd$，所以 $n\mid h$、$h\ge n$。轨道包含于 $T$ 且 $|T|\le n$，故其基数等于 $|T|$，两集合相等。于是 $y\in T$ 由某个惯性元素从 $x$ 送到。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=64#L58)

### L66 IsLocalGalois.exists_inertia_smul_eq_of_pow_eq

取 $T$ 为 $X^n-x^n$ 的所有根的集合。因为 $n>0$，它至多有 $n$ 个元素。惯性固定底域中的 $x^n=\pi$，故 $x$ 的惯性轨道在 $T$ 内，而 $y^n=x^n$ 给出 $y\in T$。又 $A(x)^n=A(\pi)$，所以 L58 给出所求惯性元素。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=69#L66)

### L79 IsLocalGalois.tame_inertia

设 $I$ 是惯性群，$f$ 是定义在 $I$ 上的乘法同态，且对所有 $g\in I$ 有 $f(g)^n=1$。设 $A(n)=1$、$y^n=\pi$，并记开核 $K=\ker f$。紧群的开子群指数有限，所以 $I/K$ 有限，而且每个元素的阶整除 $n$。由 Cauchy 定理，商群阶的每个素因子都整除 $n$，故 $[I:K]\mid n^M$ 对某个 $M$。取 $z$ 使 $z^{n^M}=y$，记 $d_0=n^{M+1}$，则 $z^{d_0}=\pi$ 且 $A(d_0)=1$。

先证固定 $z$ 的惯性元素 $r$ 属于 $K$。取任意被 $K$ 固定的 $x$。若 $u=r(x)-x\ne0$，由于 $K$ 正规，$u$ 也被 $K$ 固定。因此其惯性轨道大小 $j$ 整除 $[I:K]$，也整除 $d_0$。由 L49，$A(u)^j=A(\pi)^d$ 对某个整数 $d$。令 $b=d_0/j$，由 $A(\pi)=A(z)^{d_0}$ 可得 $A(u)=A(z)^{bd}$。置 $w=u/z^{bd}$，则 $A(w)=1$ 且 $r$ 固定分母。对 $i=0,\ldots,n-1$，L18 说明 $r^i(w)/w-1$ 赋值小于 $1$。它们的和也赋值小于 $1$。但由望远镜求和及 $r^n\in K$，有

$$
\sum_{i=0}^{n-1}\big(r^i(w)/w-1\big)
=\frac{r^n(x)-x}{u}-n=-n.
$$

这与 $A(n)=1$ 矛盾。于是 $r$ 固定 $K$ 的固定域，由闭子群的 Galois 对应有 $r\in K$。

现设 $r$ 固定 $y$，选 $\xi$ 使 $\xi^n=r(z)/z$。由于 $r(z^{n^M})=z^{n^M}$，有 $\xi^{d_0}=1$，故 $(\xi z)^{d_0}=\pi$。由 L66，某 $s\in I$ 满足 $s(z)=\xi z$。L39 在幂次根 $z$ 上给 $s^n(z)/z=\xi^n=r(z)/z$。因此 $s^{-n}r$ 固定 $z$，由上一段在 $K$ 中，故 $f(r)=f(s)^n=1$。这证明 $f$ 在 $y$ 的稳定子上平凡。

若两个惯性元素在 $y$ 上有同一个作用比值，则它们的商固定 $y$，所以 $f$ 同值。对任意 $g\in I$，$g(y)/y$ 为 $n$ 次单位根。当 $s(y)/y$ 原始时，前者是后者的某次幂，由 L39 可用 $s^i$ 的比值实现。便有 $f(g)=f(s)^i$。最后，$q$-Frobenius $\phi$ 保持 $A$，从而正规化 $I$。$\phi^{-1}(y)$ 仍为 $\pi$ 的 $n$ 次根，L35 给 $(\phi s\phi^{-1})(y)/y=\phi(s(y)/y)$。因 $A(n)=1$，Frobenius 在 $n$ 次单位根上作用为 $q$ 次幂。这是 $s^q$ 的比值，故 $f(\phi s\phi^{-1})=f(s)^q$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=106#L79)
