# 酉群的 Hasse 原理与扭范数根

### L19 exists_star_principalIdele_mul_eq

取 $z$ 使 $z+x\bar z\ne0$。若 $x\ne-1$ 可取 $z=1$，若 $x=-1$，用 exists_isUnit_sub_star 取 $z\ne\bar z$。置 $y=\overline{z+x\bar z}$，视作域中的单位。由 $w=x\bar w$ 的共轭式，$\bar xw=\bar w$，故 $yw=\bar zw+z\bar w$，该和自伴。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=22#L19)

### L27 IsStep.exists_selfAdjoint_of_norm

取 $K=L^{\langle g\rangle}$，它是 CM 域，$L/K$ 循环，且 $x\in K$。有限 idèle 范数 $N_{L/K}$ 送入 $L$ 后等于对 $g$ 的各幂取积。因此假设及有限 adele 嵌入的单射性给出 $N_{L/K}(u)=x\,\overline{N_{L/K}(u)}$。由 exists_star_principalIdele_mul_eq，乘某个主 idèle $y$ 后成为自伴。用 exists_eq_principalIdele_mul_norm，写成 $yN_{L/K}(u)=a\,w\bar w$，其中 $a\in K^\times$，$w$ 为 $K$ 的有限 idèle。

$\mu$ 在主 idèle 上为 $1$，并由题设杀掉 $N_{L/E}(u)$。由范数的传递性及与共轭相容，$\mu$ 杀掉 $N_{K/E}(w)\overline{N_{K/E}(w)}$。IsStep 的范数判据于是说明 $N_{K/E}(w)$ 在乘主 idèle 后为 $E'/E$ 的范数。取分别对应于两个循环扩张 $E'/E,L/K$ 的 Artin 特征。$w$ 的 Artin 元在限制到 $E$ 后是 $N_{K/E}(w)$ 的 Artin 元，故固定 $E'$。它还固定 $K$，因而固定 $x$。由 $E'[x]=L$，它固定 $L$，于是第二个特征在 $w$ 上也是 $1$。再用 Artin 范数判据写 $w=b\,N_{L/K}(s)$。

代入前式得 $N_{L/K}(s\bar s/u)$ 是主 idèle，由元素 $k=y/(a b\bar b)$ 给出。其在各有限处为局部范数，在无限处的全正性由 $K$ 全复得到。Hasse 范数定理给 $z\in L^\times$ 使 $N_{L/K}(z)=k$。于是 $z/(s\bar s/u)$ 的 idèle 范数为 $1$。由有限 idèle 的 Hilbert 90，存在可逆 $c$ 使 $(zu/(s\bar s))g(c)=c$。所以 $\bar c\,zu\,g(c)=\bar c\,s\bar s\,c$，显然自伴。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=61#L27)

### L70 aeval_radical_charpoly

令 $B=\operatorname{rad}(\operatorname{charpoly}M)(M)$。特征多项式整除其根基的某次幂，由 Cayley–Hamilton 得 $B$ 幂零。$M$ 正规，故 $B$ 与 $B^\ast$ 交换，从而 $B^\ast B$ 幂零且迹为零。沿 CM 域的复嵌入，伴随成为共轭转置，$\operatorname{tr}(B^\ast B)$ 成为所有矩阵项模平方的和。等于零迫使每项为零，再由嵌入单射得 $B=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=77#L70)

### L83 galois_descent_prime

Galois 群的阶等于扩张的素数次数，所以非单位的 $\sigma$ 生成全群。被 $\sigma$ 固定的元素也被其每次幂固定，故属于全群的不动域，也就是 $E$ 的像。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=84#L83)

### L88 adeleMap_galois_descent

$\sigma$ 生成 Galois 群，而 $\mathrm{adeleMap}$ 与迭代相容，故 $x$ 为整个群所固定。由 mem_range_finAdeleIncl_iff，它在 $E$ 的有限 adele 的像中。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=90#L88)

### L96 U.hasse_principle_coboundary

非平凡 $\sigma$ 的阶是素数扩张次数。将扭范数条件送入一般线性群，按该阶用 hilbert90_gl 得到 $g\in\mathrm{GL}_n(E')$ 使 $s\sigma(g)=g$。由有限 adele 上的假设 $s=u\sigma(u)^{-1}$，$u^{-1}g$ 为 $\sigma$ 所固定。由 adeleMap_galois_descent 及 exists_gl_map_eq_of_fixed，降为 $y\in\mathrm{GL}_n(\mathbb A_{E,f})$。同时 $s$ 是酉矩阵，故对 $s\sigma(g)=g$ 取 Gram 矩阵可知 $g^\ast g$ 被 $\sigma$ 固定。用 galois_descent_prime 将其降为 $E$ 上可逆 Hermitian 矩阵 $J$。

在各无限处，用相应复嵌入下的 $g$ 说明 $J$ 等距于标准形式。在有限处，$y$ 扩张后化为 $u^{-1}g$，因 $u$ 酉，其 Gram 矩阵仍为 $J$ 的像，从 adele 嵌入的单射性得到有限处等距。由 Space.landherr，存在 $l\in\mathrm{GL}_n(E)$ 使 $l^\ast Jl=I$。将 $g$ 右乘 $l$，积是酉矩阵，且 $\sigma$ 固定 $l$，故仍满足 $s\sigma(gl)=gl$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=118#L96)

### L125 类型类实例 L125

酉矩阵 $\gamma$ 的共轭转置是逆矩阵，因而与 $\gamma$ 交换。这就是正规性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source#L125)

### L129 U.isRootQuotient_conj

由 $\gamma c=c\gamma'$，多项式求值满足 $z(\gamma)=cz(\gamma')c^{-1}$。因 $c$ 酉，对这条式作伴随后也是由 $c$ 共轭。将 $a\,z(\gamma')^\ast=z(\gamma')$ 以 $c$ 共轭，得到所需等式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=131#L129)

### L133 U.isRootQuotient_map

对根商等式逐项应用 $f$。矩阵多项式求值与映射系数相容，且 $f$ 与共轭交换，故伴随也与这次映射交换。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=134#L133)

### L136 U.existsUnique_isRootQuotient

写 $Z=z(\gamma)$。若 $Z$ 可逆，则 $Z^\ast$ 可逆，根商等式唯一决定 $a=Z(Z^\ast)^{-1}$。$\gamma$ 酉使任何 $Z$ 与其伴随交换，由此直接计算 $a^\ast a=I$，所以该唯一矩阵是酉矩阵且满足等式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=139#L136)

### L141 IsRootQuotient.mul

记 $Z=z(\gamma)$、$W=w(\gamma)$。$W$ 与 $Z^\ast$ 交换，因为两者是 $\gamma$ 与 $\gamma^\ast=\gamma^{-1}$ 的多项式。由 $yW^\ast=W$、$xZ^\ast=Z$，有 $xy(ZW)^\ast=xWZ^\ast=xZ^\ast W=ZW$，即乘积的根商条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=142#L141)

### L144 IsMatchingPair.mul

对 $K\cap L$ 中的扭共轭，两个函数因子各自不变，所以乘积不变。乘积函数的支撑包含于两个因子的支撑，故每个需要处理且 $\sigma$ 固定的 $P$ 可分别用两条匹配假设，取根多项式 $z,w$。

对乘积取多项式 $zw$。因为 $uv=0$，有 $(1-u)(1-v)=1-(u+v)$，故由两根在补幂等元上的等式可得乘积的补幂等元条件。矩阵求值的行列式相乘，保持在单位子群 $D$ 中。扭范数与多项式乘法相容。由 IsRootQuotient.mul 及
\[
 (1+u(\gamma-1))(1+v(\gamma-1))=1+(u+v)(\gamma-1),
\]
得到 $u+v$ 的扭范数根商条件。

若 $a$ 是 $(u+v)zw$ 的根商，分别乘自伴幂等元 $u,v$。因 $u^2=u,v^2=v,uv=0$ 及补幂等元上的等式，$u zw=u z$、$v zw=v w$，故 $a$ 同时是这两个根的根商。对满足扭范数条件的 $a$，两个原匹配给出各函数值等式，相乘即为所求。若 $\delta$ 的乘积函数非零，则两个函数因子都非零，各自的陪集结论给出 $a^{-1}\delta\in K\cap L$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=153#L144)

### L155 IsRootQuotient.twistedNorm_eq_mul

记 $N_q$ 为长度 $q$ 的扭范数，置 $D_q=N_q(c)N_q(a^{-1}c)^{-1}$。对 $q$ 归纳，证明 $N_q(z)(\gamma)$ 可逆，且 $D_q$ 是它的根商。零步两者都是单位元。后继步对旧根商应用 $\sigma$，再用 $\gamma c=c\,\sigma(\gamma)$ 经 $c$ 共轭回来，最后乘 $z$ 的根商 $a$。由 isRootQuotient_map、isRootQuotient_conj 和 IsRootQuotient.mul，所得矩阵 $c\sigma(D_q)c^{-1}a$ 正是 $N_{q+1}(z)$ 的根商。扭范数的后继公式给出这个矩阵等于 $D_{q+1}$，同一求值与共轭关系使后继多项式的值是可逆因子的乘积。取 $q=p$，由 existsUnique_isRootQuotient，$D_p$ 等于假设给出的另一个根商 $\gamma$，移项即得所求。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=162#L155)
