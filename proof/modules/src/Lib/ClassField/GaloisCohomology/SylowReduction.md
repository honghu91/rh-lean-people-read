# Shapiro 引理、Kummer 余循环与 Sylow 约化

### L21 QZChar.comap

把连续特征 $\chi$ 送到 $\chi\circ\varphi$。复合保持连续性，且按点相加与复合交换。源码由余循环的拉回映射 `pairMapZ1` 实现。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source#L21)

### L23 QZChar.exists_ker_eq_of_isCyclic

开正规子群 $U$ 的商 $Q=\Gamma/U$ 有限。若它循环，记阶为 $d$，取生成元把 $Q$ 识别为加法群 $\mathbb Z/d\mathbb Z$，再用单射 $a\mapsto a/d+\mathbb Z$。与商映射复合给连续特征，因为有限商离散。后两步均为单射，所以特征的核恰是 $U$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=25#L23)

### L29 DiscreteModule.funModule_apply_one

函数模的作用为 $(uF)(x)=u\cdot F(u^{-1}x)$。当 $u\in U$ 时，$u^{-1}$ 固定平凡陪集 $U$，因而 $(uF)(U)=u\cdot F(U)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=30#L29)

### L34 DiscreteModule.shapiroZ1

将一次余循环沿 $U\hookrightarrow\Gamma$ 限制，再将各函数值在陪集 $U$ 处求值。L29 说明求值与 $U$ 的作用交换，故 `pairMapZ1` 给出该线性映射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=35#L34)

### L39 DiscreteModule.shapiroH2

同样将二余循环限制到 $U$ 并在平凡陪集求值。L29 的等变性保证它既保留二余循环又把上边界送到上边界，所以 `pairMapH2` 在上同调上给出此映射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=40#L39)

### L44 DiscreteModule.corestrictH0

对 $U$ 固定元 $y$ 取 $\sum_{x\in\Gamma/U}s(x)y$，其中 $s(x)$ 是选定的代表。换成 $s(x)u$ 不改变该项。左乘 $\Gamma$ 元素只打乱各陪集，故所得和为 $\Gamma$ 所固定。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source#L44)

### L49 DiscreteModule.exists_coset_section

先任取各左陪集 $x$ 的代表 $r(x)$，令 $s(x)=r(x)r(U)^{-1}$。右因子属于 $U$，所以 $s(x)$ 仍代表 $x$，且 $s(U)=1$。又 $g s(g^{-1}x)$ 与 $s(x)$ 同代表 $x$，故 $s(x)^{-1}g s(g^{-1}x)\in U$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=52#L49)

### L56 DiscreteModule.shapiro_H0

令 $y=F(U)$。函数 $F$ 为 $\Gamma$ 所固定，故由 L29，$y$ 为 $U$ 所固定。将 $s(x)F=F$ 在 $x$ 处取值，利用 $s(x)^{-1}x=U$，即得 $F(x)=s(x)y$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=58#L56)

### L60 DiscreteModule.shapiro_H1

记 $F(g)(x)$ 为余循环 $F$ 在 $(g,x)$ 的值。定义 $n(gU)=g m-F(g)(gU)$。若把 $g$ 换成 $gu$，由 $F(gu)(gU)=F(g)(gU)+gF(u)(U)$ 以及 $F(u)(U)=u m-m$，表达式不变。对任意 $h$，在 $x=hkU$ 处计算，得
$$
(hn-n)(hkU)=hk m-hF(k)(kU)-hk m+F(hk)(hkU)=F(h)(hkU).
$$
每个 $x$ 都可如此写，故 $F(h)=hn-n$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=63#L60)

### L71 DiscreteModule.shapiroH2_injective

设连续二余循环 $F$ 的像为零。取连续一上链 $c$，使 $F(a,b)(U)=a c(b)-c(ab)+c(a)$ 对 $a,b\in U$ 成立。用 L49 的代表 $s$，写 $t(x,g)=s(x)^{-1}g s(g^{-1}x)$。定义
$$
B(g)(x)=s(x)c(t(x,g))-F(s(x),t(x,g))(x)+F(g,s(g^{-1}x))(x).
$$
$B$ 连续，因为陪集空间有限离散，各个 $t(x,g)$ 在 $g^{-1}x$ 固定的开集上连续。

为验 $dB=F$，固定 $g,k,x$。记 $y=g^{-1}x$、$z=k^{-1}y$，再记 $p=s(x)$、$u=s(y)$、$v=s(z)$、$q=t(x,g)$、$r=t(y,k)$。于是 $pq=gu$、$ur=kv$ 且 $qr=t(x,gk)$。在 $gB(k)(y)-B(gk)(x)+B(g)(x)$ 中，含 $c$ 的项合为 $pF(q,r)(U)$。由二余循环等式在 $(p,q,r)$ 处的应用，它连同 $F(p,qr)(x)-F(p,q)(x)$ 化为 $F(pq,r)(x)$。再用 $(g,u,r)$ 的等式，加入 $F(g,u)(x)-gF(u,r)(y)$ 后化为 $F(g,kv)(x)$。最后用 $(g,k,v)$ 的等式，加入余下的 $gF(k,v)(y)-F(gk,v)(x)$ 后得到 $F(g,k)(x)$。故 $F$ 是上边界，映射的核为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=77#L71)

### L79 DiscreteModule.index_smul_eq_sum_const

$\Gamma/U$ 有 $[\Gamma:U]$ 个陪集，因此对值恒为 $m$ 的函数求和就是 $[\Gamma:U]m$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=80#L79)

### L85 DiscreteModule.mapH2_sum_eq_index_smul

把 $\alpha$ 的二余循环看成取值于常值函数的余循环。它的 Shapiro 像正是 $\alpha$ 对 $U$ 的限制，按假设也等于 $\beta$ 的像。由 L71 两类相等，再对常值函数求和，用 L79 即得 $[\Gamma:U]\alpha$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=87#L85)

### L89 DiscreteModule.cyclicClass_corestrictH0

设 $w$ 为 $U$ 固定元。函数 $f(gU)=gw$ 良定义且为 $\Gamma$ 所固定，其在 $U$ 的值为 $w$，总和为 $v$。形成系数取于函数模的循环类 $(\chi,f)$。限制到 $U$ 后在平凡陪集求值，得到 $(\chi|_U,w)$，即 $\alpha|_U$。由 L85，对函数值求和得到 $[\Gamma:U]\alpha$。同一个求和映射把代表二余循环 $\operatorname{carry}(\chi(g),\chi(k)) f$ 送到 $\operatorname{carry}(\chi(g),\chi(k))v$，所以结果是 $(\chi,v)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=94#L89)

### L96 DiscreteModule.index_smul_eq_zero_of_resH2

在 L85 取 $\beta=0$。若 $\alpha$ 对 $U$ 的限制为零，求和后便有 $[\Gamma:U]\alpha=0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=97#L96)

### L102 DiscreteModule.resH2_cyclicClass_eq_zero

将符号限制到 $U'$，其第一变量变为 $\chi|_{U'}$，第二变量可写作 $kr$，其中 $r$ 被 $U'$ 固定。由循环类的双加法，$(\chi|_{U'},kr)=(k\chi|_{U'},r)$。后一个特征为零，故该类为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=105#L102)

### L107 isGalois_fixedFieldOf

在正规子群 $U$ 的固定域内，若 $x$ 被 $U$ 固定，则对 $\gamma\in\Gamma'$ 和 $u\in U$ 有 $u(\gamma x)=\gamma((\gamma^{-1}u\gamma)x)=\gamma x$。所以每个 $\gamma$ 保持固定域。$\Gamma'$ 映满 $\Omega/K$ 的自同构群，因而由 `normal_iff_forall_map_le'` 得正规性。可分性沿用大扩张的可分性，故固定域在 $K$ 上为 Galois 扩张。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=109#L107)

### L113 kummer_cup_eq_neg_cyclicClass

令 $r(g)$ 是 $\xi(g)$ 在 $0,\ldots,n-1$ 中的代表，记 $c(g,h)$ 为 $r(g)/n$ 与 $r(h)/n$ 相加的进位。于是 $r(g)+r(h)-r(gh)=nc(g,h)$。对连续一上链 $b(g)=r(g)a$，计算
$$
(db)(g,h)=r(h)(ga-a)+c(g,h)\,na=z(g,h)+c(g,h)w .
$$
这正是 $z$ 与循环类的代表之和，故两类互为负元。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=119#L113)

### L124 hilbert90_unitsRep

将单位群写回乘法，连续余循环 $f$ 在单位元取 $1$。由 `exists_openNormalSubgroup_apply_eq`，存在开正规子群 $U$，使 $f|_U=1$。以 $T_g(x)=f(g)\,g(x)$ 定义 $\Omega$ 上的半线性作用。余循环等式给 $T_gT_h=T_{gh}$，而 $U$ 在此作用下固定 $1$。由 Galois 对应，$U$ 等于其固定域的逐点固定子群，且 $U$ 有有限指数。Galois 下降引理 `mem_span_fixed` 因而将 $1$ 写成全群不动向量的 $\Omega$ 线性组合，其中至少有一个非零不动向量 $x$。此时 $f(g)g(x)=x$，取 $m=x^{-1}$ 就有 $f(g)=g(m)/m$。 [`mem_span_fixed`](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean#l22-mem_span_fixed) [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=130#L124)

### L138 exists_kummer_cocycle

由代数闭性取 $a^n=x$。因 $x$ 不变，$g(a)/a$ 是 $n$ 次单位根。选定的根幂同构 $j:\mathbb Z/n\mathbb Z\to\mu_n$ 给出唯一的 $\xi(g)=j^{-1}(g(a)/a)$，而连续的上边界 $g\mapsto g(a)/a$ 取离散值，故 $\xi$ 连续。模 $n$ 圆分特征平凡，故 $g$ 固定每个 $n$ 次单位根。于是 $(gh)(a)/a=(g(a)/a)(h(a)/a)$，所以 $\xi$ 是同态。若 $b^n=x$，则 $b/a$ 是不变的 $n$ 次单位根，故 $g(b)/b=g(a)/a$，同一个 $\xi$ 对所有 $b$ 成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=145#L138)

### L149 DiscreteModule.HoldsCorestrictions

该条件要求 $Y$ 包含每个全群上边界。它还要求对每个 $y\in Y'$ 有一个取函数模值的提升 $F$，L34 的 Shapiro 映射把 $F$ 送到 $y$，而对 $F$ 的函数值求和给出 $Y$ 中的余循环。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=150#L149)

### L153 DiscreteModule.resH2_swap

两个迭代限制的目标群分别以隶属 $V$ 再隶属 $U$，以及隶属 $U$ 再隶属 $V$ 的顺序表示 $U\cap V$。交换这两层成员条件给群同构，与包含到 $\Gamma$ 的映射相容。沿它将一边的限制类拉回，就是另一边的限制类，所以零类仍为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=155#L153)

### L159 DiscreteModule.mem_of_prime_step

令 $a$ 为 $\alpha$ 在 $H^2(\Gamma,M)/S$ 中的像。若素数 $\ell$ 整除 $a$ 的加法阶，考虑有限群 $Q=\Gamma/W$。在所有原像上有某个 $\alpha-s$ 消失的 $\ell$ 子群中，选包含意义下极大的 $K$，令 $|K|=\ell^n$，并取相应的 $s\in S$。这种子群至少有平凡子群，因为 $\alpha|_W=0$。由 L96，$[Q:K]$ 杀掉全群上的类 $\alpha-s$，进而杀掉 $a$，所以 $\ell$ 整除 $[Q:K]$。于是 $\ell^{n+1}\mid |Q|$。由 `Sylow.exists_subgroup_card_pow_succ`，可把 $K$ 扩到阶 $\ell^{n+1}$ 的 $L$。

$K$ 在 $\ell$ 群 $L$ 中指数为 $\ell$，故正规。令 $U$ 为 $L$ 的原像，$V$ 为 $K$ 的原像视作 $U$ 的子群。它们含 $W$，且开，$V$ 在 $U$ 中正规且指数为 $\ell$。迭代限制与限制到原像相同（交换嵌套成员条件时用 L153），故 $\alpha-s$ 在 $V$ 上消失。素数指数假设给 $s'\in S$ 使 $\alpha-s'$ 在 $U$ 上消失，和 $K$ 极大矛盾。因此没有素数整除 $a$ 的加法阶，该阶为 $1$，于是 $\alpha\in S$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=175#L159)
