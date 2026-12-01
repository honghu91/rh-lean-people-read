# 点函子、局部项与切空间多项式

### L17 moduleCoeff

先将 $F$ 的模值通过遗忘函子看成阿贝尔群，再用 `liftCoeff` 提升到上同调所用的宇宙。箭头仍由 $F$ 的底加法同态给出。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L17)

### L19 类型类实例 L19

模范畴中的标量作用给 $k\to\operatorname{End}(F)$，每个标量在 $F$ 的各对象上同时作倍乘，线性性保证自然。沿遗忘并提升阿贝尔群的函子右合成，把这些自然自同态送到系数函子上的自然自同态。取这两个保持环运算的映射的复合。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=20#L19)

### L23 CommAlg

取交换 $k$ 代数范畴，底环和底类型均取这里指定的小宇宙。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L23)

### L27 CommAlg.homOfRingHom

若环同态 $f:A\to T$ 满足 $f\circ(k\to A)=(k\to T)$，就可把 $f$ 与此等式组合成 $k$ 代数同态，并视为范畴中的箭头。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L27)

### L33 restrictAlg

对 $k'$ 代数 $A$，沿 $k\to k'$ 限制标量，使 $k$ 经 $k'$ 作用在 $A$ 上。原箭头保持 $k'$ 的结构映射，故也保持 $k$ 的复合结构映射。保留各箭头的底函数即可满足函子法则。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=34#L33)

### L38 specAlg

将 $k$ 代数 $A$ 先沿 $R\to k$ 视为 $R$ 代数，再取 $\operatorname{Spec}A$，结构映射由 $R\to k\to A$ 诱导。取谱使环同态的方向反转，所以值落在 $\operatorname{Spec}R$ 上概形范畴的反范畴。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=39#L38)

### L43 algPoints

对 $\operatorname{Spec}R$ 上的概形用提升后的 Yoneda 函子，再把测试对象沿 `specAlg` 限制为 $k$ 代数的谱。这样每个 $A$ 处求得的对象是 $\operatorname{Spec}A$ 到该概形的态射集合，态射须与到 $\operatorname{Spec}R$ 的结构映射交换。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L43)

### L47 algPointsOf

把 `algPoints` 作用在指定概形 $X$ 上，得到 $A\mapsto\operatorname{Hom}_{/\operatorname{Spec}R}(\operatorname{Spec}A,X)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L47)

### L51 eq_C_of_toLaurent_eq

对 $P(T)=Q(T^{-1})$ 应用 Laurent 多项式的非负次截取 `trunc`。左边返回 $P$；右边展开 $Q$ 的有限项后只保留常数项 $c=Q(0)$，故 $P=C(c)$。将此代回，并对 Laurent 多项式施以反演 $T\mapsto T^{-1}$，得到 $Q$ 的 Laurent 像为同一常数。普通多项式到 Laurent 多项式的嵌入单射，故 $Q=C(c)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=53#L51)

### L58 fst_surjective_and_kerIdeal_sq

投影 $(a,m)\mapsto a$ 有截面 $a\mapsto(a,0)$，故满射。核中的元素都形如 $(0,m)$，平方零扩张的乘法使任意两个这样的元素相乘为零，故核理想的平方为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=59#L58)

### L63 SqZeroExt.fst

把平凡平方零扩张的第一投影打包为 $k$ 代数同态，每个 $(a,m)$ 映到 $a$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L63)

### L67 PointsIn

取 `algPointsOf` 在 $A$ 的值，即 $W$ 或 $X$ 的 $A$ 值点。它们是在 $\operatorname{Spec}R$ 上从 $\operatorname{Spec}A$ 到指定概形的态射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source#L67)

### L71 PointsIn.map

给定 $\phi:A\to B$，沿 $\operatorname{Spec}\phi:\operatorname{Spec}B\to\operatorname{Spec}A$ 预合成 $A$ 值点，得到 $B$ 值点。这正是点函子在 $\phi$ 上的映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=72#L71)

### L77 IsTangentPoly

取有限生成 $k$ 模 $T$、$W(k\oplus T^\vee)$ 中在 $y$ 上方的点 $v$，以及 $A\in\operatorname{End}_k(T)$。每个 $x\in T$ 以 $T^\vee$ 在 $x$ 处求值诱导平方零扩张的映射，得到 $W(k[\varepsilon])$ 中的点 $f(x)$。要求 $T$ 的秩为 $d$，$x\mapsto c(f(x))$ 单射，且对所有 $x$ 有 $u(f(x))=c(f(Ax))$。最后在每个 $t\in k$ 上要求 $P(t)=P(0)\det(1-tA)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=80#L77)

### L85 IsNullFamily

对每个 $c$，将重合点记作带标记的对 $(i,y)$，其中 $i\in\operatorname{supp}(a)$，$y$ 是满足 $c(y)=u_i(y)$ 的 $k$ 值点。若为每个这样的对指定了一个 $d$ 维切空间多项式 $P_{i,y}$，且都满足 $P_{i,y}(1)\ne0$，就要求重合集有限，并有
$$
\sum_{(i,y)} a_i\,\frac{[t^h]P_{i,y}(t)}{P_{i,y}(1)}=0 .
$$

[Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=88#L85)

### L92 CongruenceRelation

对特征 $p$ 的任意域 $k$ 和任意 $k$ 值点 $x$，若 $x$ 的结构映射消去 $\mathfrak p$ 中的每个元素，就考察点 $u_i\circ x\circ\operatorname{Spec}(\operatorname{Frob}_p^{a_i})$。要求以 $m_i$ 计权的这些点形式相消，亦即满足 `Cancels`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=94#L92)

### L99 IsGaloisCovering

给定有限群 $\Delta$ 到 $W$ 自同态的作用，要求每个作用箭头在 $c$ 上方，即与 $c$ 复合后仍是 $c$，且 $c$ 在底空间上满射。对任意特征零域，两个在 $Z$ 中有同一像的域值点，必须恰由一个 $\Delta$ 元素联系。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean&view=source&end=103#L99)
