# 光滑表示的紧子群平均

设 $\rho$ 为拓扑群 $G$ 在复向量空间 $V$ 上的光滑表示，$H$ 为紧子群。对每个向量，$H$ 上的轨道函数局部常值，可在有限个陪集上取算术平均。相应算子 $P_H$ 投影到 $H$ 固定空间。 [双陪集平均与层的变化](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l32-classintegral)

### L16 IsSmoothRep

每个向量 $x$ 都有恒等元的一个邻域，其中所有元素满足 $\rho(g)x=x$。它等价于每个向量的稳定子是开子群。 [Lean 源码 · 以恒等元邻域给出光滑性的条件](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=16#L15)

### L19 IsUnitary

给定半双线性形式 $B$，要求对每个非零 $x$ 有 $B(x,x)>0$，并要求 $B(\rho(g)x,\rho(g)y)=B(x,y)$ 对所有 $g,x,y$ 成立。 [Lean 源码 · 定义正定且不变的形式](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=19#L18)

### L21 限制标量到有理数

沿 $\mathbb Q\to\mathbb C$ 限制向量空间的标量，从而可用有理权重定义类平均。 [Lean 源码 · 复向量空间的有理标量结构](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source#L21)

### L23 单个双陪集

取左子群为 $\{1\}$、右子群为整个 $G$。任意 $g$ 都在 $1\cdot G$ 中，因此双陪集空间只有恒等元对应的类。 [Lean 源码 · 用双陪集相等判据识别唯一元素](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=24#L23)

### L28 紧群上的有限型条件

当 $G$ 紧时，对 $\{1\}$ 和 $G$ 这对左右子群，双陪集空间由 L23 知只有一个类，每个相应稳定子都是平凡群。右子群是全空间，既开又紧，因此满足类平均所需的有限型条件。 [Lean 源码 · 检查双陪集、稳定子、开性与紧性](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=29#L28)

### L31 orbit_mem_smoothInvariants

在紧群 $H\times H$ 上令 $F(a,b)=\rho(a^{-1}b)x$。左侧平凡子群的不变性自动成立。右乘 $(u,v)$ 后，$F(au,bv)=F(a,b)$ 恰当 $\rho(b^{-1}a u^{-1}a^{-1}b v)x=x$。对每个 $(a,b)$，括号内的群元随参数连续，且在 $(u,v)=(1,1)$ 时为 $1$。由光滑性，该等式在一个局部邻域成立。用 $H\times H$ 的紧性，可统一选取 $(u,v)$ 的一个单位邻域，使等式对所有 $(a,b)$ 成立。于是 $F$ 的右稳定子开。 [Lean 源码 · 将向量稳定邻域统一到紧参数集上](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=35#L31)

### L39 compactMean

对 $x$ 取函数 $(a,b)\mapsto\rho(a^{-1}b)x$ 在 $H\times H$ 上的归一化类平均。由 L31，各轨道函数都可在有限陪集上平均。加法与复标量乘法和此平均交换，得到线性算子 $P_H$。 [Lean 源码 · 以类平均构造线性自映射](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=41#L37)

### L46 apply_compactMean

若 $h\in H$，在平均中的第一个坐标右乘 $h$，则 $(ah)^{-1}b=h^{-1}a^{-1}b$。将 $\rho(h)$ 作用于新被积函数就恢复原函数。平均对右平移不变，并与线性作用交换，因此 $\rho(h)P_Hx=P_Hx$。 [Lean 源码 · 平移第一个坐标再移出 $\rho(h)$](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=47#L46) · [类平均与右平移及加法映射](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l180-map_classintegral)

### L49 compactMean_apply

计算 $P_H(\rho(h)x)$ 时，被积函数是 $\rho(a^{-1}bh)x$。第二个坐标右平移 $b\mapsto bh$ 保持平均，所以 $P_H(\rho(h)x)=P_Hx$。 [Lean 源码 · 平移平均的第二个坐标](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=50#L49)

### L52 map_compactMean_of_const

设 $\phi$ 半线性，且对所有 $h\in H$ 有 $\phi(\rho(h)x)=c$。半线性映射保留类平均的有理权重，所以可先将 $\phi$ 作用在被积函数上。因为每个 $a^{-1}b\in H$，新函数恒等于 $c$。常值函数的归一化平均给出 $\phi(P_Hx)=c$。 [Lean 源码 · 将映射移入平均并计算常值](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=54#L52)

### L59 map_compactMean_of_factor

设线性映射 $\phi$ 在 $\rho(K)$ 下不变。对每个 $k\in H$，存在 $u$ 使 $gug^{-1}\in K$ 且 $\rho(u^{-1}k)x=x$。于是

$$
\phi(\rho(gk)x)
=\phi\!\left(\rho(gug^{-1})\,\rho(g)\,\rho(u^{-1}k)x\right)
=\phi(\rho(g)x).
$$

对 $\phi\circ\rho(g)$ 使用 L52，就得到 $\phi(\rho(g)P_Hx)=\phi(\rho(g)x)$。 [Lean 源码 · 用两个因子的稳定条件使平均的值成为常数](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=62#L56)

### L64 compactMean_mem_levelSpace

L46 对每个 $h\in H$ 给出 $\rho(h)P_Hx=P_Hx$，这就是平凡字符的层空间成员条件。 [Lean 源码 · 将不变性写成层空间成员关系](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source#L64)

### L66 compactMean_eq_self

若 $x$ 被 $H$ 固定，整个轨道函数恒等于 $x$，故由 L52 得 $P_Hx=x$。结合 L64，$P_H$ 是固定空间上的投影。 [Lean 源码 · 对固定向量计算常值平均](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=67#L66)

### L74 IsUnitary.adjoint_eq_inv

在不变等式中把第二个向量写为 $\rho(g^{-1})y$，即得 $B(\rho(g)x,y)=B(x,\rho(g^{-1})y)$。 [Lean 源码 · 在不变等式中代入逆元作用](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=74#L71)

### L78 IsUnitary.compactMean_adjoint

由于 $P_Hx$ 被 $H$ 固定，应用 L74 可知 $B(P_Hx,\rho(h)y)=B(P_Hx,y)$。对 $h$ 平均，得到 $B(P_Hx,P_Hy)=B(P_Hx,y)$。同理，$P_Hy$ 固定给出 $B(P_Hx,P_Hy)=B(x,P_Hy)$。因此 $P_H$ 对 $B$ 自伴。 [Lean 源码 · 在内积的两个变量分别使用常值平均](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=80#L76)
