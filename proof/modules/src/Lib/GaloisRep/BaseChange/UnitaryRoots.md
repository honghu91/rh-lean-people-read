# 酉群的 Hasse 原理与扭范数根

### L19 exists_star_principalIdele_mul_eq

设 $w=x\bar w$。取 $z$ 使 $z+x\bar z\ne0$：若 $x\ne-1$，可取 $z=1$；若 $x=-1$，取 $z\ne\bar z$。置 $y=\overline{z+x\bar z}$，这是域中非零元，故给出主 idèle。取原式的共轭得 $\bar xw=\bar w$，所以 $yw=\bar zw+z\bar w$，其共轭等于自身。 [CM 域中存在与共轭不同的元素](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l113-exists_isunit_sub_star) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=22#L19)

### L27 IsStep.exists_selfAdjoint_of_norm

设 $E'/E$ 为扩张步，$L=E'[x]$ 为 CM 域，$g\in\operatorname{Gal}(L/E)$ 固定 $x$，且有限 idèle $u$ 属于 normKer。取 $K=L^{\langle g\rangle}$。它是 CM 域，因为 $L$ 的共轭保持 $K$ 且在每个复嵌入下仍给出复数共轭；$L/K$ 循环，且 $x\in K$。有限 idèle 范数 $N_{L/K}$ 送入 $L$ 后等于按 $g$ 的各次幂取积。故题设的扭范数等式及嵌入单射性给出 $N_{L/K}(u)=x\,\overline{N_{L/K}(u)}$。乘某个主 idèle $y$ 后成为自伴，于是由 CM 域的范数分解写成 $yN_{L/K}(u)=a\,w\bar w$，其中 $a\in K^\times$，$w$ 为 $K$ 的有限 idèle。 [乘主 idèle 得到自伴元](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l19-exists_star_principalidele_mul_eq) · [自伴 idèle 的 CM 范数分解](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm)

$\mu$ 在主 idèle 上平凡，并由题设消去 $N_{L/E}(u)$。取上式的范数到 $E$，用范数的传递性及与共轭相容，得 $\mu$ 消去 $N_{K/E}(w)\overline{N_{K/E}(w)}$。扩张步的范数判据说明 $N_{K/E}(w)$ 是主 idèle 与 $E'/E$ 范数的积。取分别对应于循环扩张 $E'/E$ 和 $L/K$ 的 Artin 特征。$w$ 的 Artin 元限制到基域对应 $N_{K/E}(w)$ 的 Artin 元，故固定 $E'$。它也固定 $K$，从而固定 $x$。由 $E'[x]=L$，它固定 $L$，所以第二个特征在 $w$ 上取一。Artin 范数判据给出 $w=b\,N_{L/K}(s)$，其中 $b$ 为主 idèle。 [扩张步的范数条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l60-isstep) · [Artin 映射与范数相容](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l169-artinmap_adelenorm) · [Artin 特征的范数判据](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l62-char_artinmap_eq_one_iff)

代入得 $N_{L/K}(s\bar s/u)$ 是由 $k=y/(a b\bar b)$ 给出的主 idèle。故 $k$ 在各有限处为局部范数。$K$ 全复，故全正性条件自动满足。由 Hasse 范数定理取 $z\in L^\times$ 使 $N_{L/K}(z)=k$。于是 $z/(s\bar s/u)$ 的 idèle 范数为 $1$。有限 idèle 的 Hilbert 90 给出可逆 $c$，使 $(zu/(s\bar s))g(c)=c$，于是 $\bar c\,zu\,g(c)=\bar c\,s\bar s\,c$ 等于自身的共轭。 [Hasse 范数定理](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l46-hasse_norm) · [有限 idèle 的 Hilbert 90](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l166-hilbert90_finite_idele) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=61#L27)

### L70 aeval_radical_charpoly

令 $B=\operatorname{rad}(\operatorname{charpoly}M)(M)$。特征多项式整除其根基的某次幂，由 Cayley–Hamilton 得 $B$ 幂零。$M$ 正规，故 $B$ 与 $B^\ast$ 交换，从而 $B^\ast B$ 幂零且迹为零。沿 CM 域的复嵌入，伴随成为共轭转置，$\operatorname{tr}(B^\ast B)$ 成为所有矩阵项模平方的和。等于零迫使每项为零，再由嵌入单射得 $B=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=77#L70)

### L83 galois_descent_prime

Galois 群阶为扩张的素数次数，因此非恒等的 $\sigma$ 生成全群。被 $\sigma$ 固定的元素也被其所有幂固定，故在整个 Galois 群的不动域内，即 $E$ 的像。 [Galois 群由幂枚举](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l90-bijective_pow_gal) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=84#L83)

### L88 adeleMap_galois_descent

$\sigma$ 生成 Galois 群，且 $\mathrm{adeleMap}$ 与取幂相容。故被生成元固定的 $x$ 也被全群固定。由有限阿代尔的 Galois 固定点判据，它来自 $E$ 的有限阿代尔。 [有限阿代尔的 Galois 固定点](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l150-mem_range_finadeleincl_iff) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=90#L88)

### L96 U.hasse_principle_coboundary

设 $E$ 稳定不分歧，$E'/E$ 的 Galois 次数为素数，$\sigma\ne1$。给定扭曲范数为一的有理酉矩阵 $s$，且在有限阿代尔上 $s=u\sigma(u)^{-1}$，其中 $u$ 酉。将范数条件传到一般线性群，由 Hilbert 90 取 $g\in\mathrm{GL}_n(E')$ 使 $s\sigma(g)=g$。代入 $s$ 的阿代尔表达可知 $u^{-1}g$ 被 $\sigma$ 固定。逐项下降有限阿代尔，继而下降可逆矩阵，得 $y\in\mathrm{GL}_n(\mathbb A_{E,f})$。又因 $s$ 酉，对 $s\sigma(g)=g$ 取 Gram 矩阵表明 $g^\ast g$ 也被 $\sigma$ 固定，故降为 $E$ 上的可逆 Hermitian 矩阵 $J$。 [降下 Galois 固定的有限阿代尔](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l88-adelemap_galois_descent) · [降下逐项固定的可逆矩阵](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l45-exists_gl_map_eq_of_fixed) · [素数次扩张的不动域](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l83-galois_descent_prime)

在各无穷处，相应复嵌入下的 $g$ 表明 $J$ 等距于标准形式。在有限阿代尔上，$y$ 扩张后等于 $u^{-1}g$。由 $u$ 酉，其 Gram 矩阵是 $J$ 的像，故由阿代尔嵌入单射性，$y$ 给出有限处等距。于是 Landherr 定理给 $l\in\mathrm{GL}_n(E)$ 使 $l^\ast Jl=I$。将 $g$ 右乘 $l$，积为酉矩阵，且 $\sigma$ 固定 $l$，因此仍满足 $s\sigma(gl)=gl$。 [Hermitian 形式的 Landherr 局部整体定理](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean#l82-spacelandherr) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=118#L96)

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

设 $u,v$ 为正交的自共轭幂等元，两个匹配对的水平分别为 $K,L$，且使用共同的扭转、基变换映射和行列式子群。对 $K\cap L$ 中的扭共轭，两个函数因子各自不变，故积也不变。乘积函数的支撑包含于两因子的支撑，故每个需要处理且被 $\sigma$ 固定的 $P$ 都落在两个匹配条件内。分别取根多项式 $z,w$。

取多项式 $zw$。因 $uv=0$，有 $(1-u)(1-v)=1-(u+v)$，将两个补幂等元上的关系相乘，得到乘积的补幂等元条件。矩阵求值的行列式相乘，仍落在单位子群 $D$。扭范数与多项式乘法相容，且根商可相乘。
\[
 (1+u(\gamma-1))(1+v(\gamma-1))=1+(u+v)(\gamma-1),
\]
由此得到 $u+v$ 的扭范数根商条件。 [根商的乘法](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l141-isrootquotientmul)

若 $a$ 是 $(u+v)zw$ 的根商，分别乘自伴幂等元 $u,v$。因 $u^2=u,v^2=v,uv=0$ 及补幂等元上的等式，$u zw=u z$、$v zw=v w$，故 $a$ 同时是这两个根的根商。对满足扭范数条件的 $a$，两个原匹配给出各函数值等式，相乘即为所求。若 $\delta$ 的乘积函数非零，则两个函数因子都非零，各自的陪集结论给出 $a^{-1}\delta\in K\cap L$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=153#L144)

### L155 IsRootQuotient.twistedNorm_eq_mul

记 $N_q$ 为长度 $q$ 的扭范数，置 $D_q=N_q(c)N_q(a^{-1}c)^{-1}$。对 $q$ 归纳，证明 $N_q(z)(\gamma)$ 可逆，且 $D_q$ 是其根商。零步两者均为一。后继步将旧根商先映过 $\sigma$，用 $\gamma c=c\,\sigma(\gamma)$ 经 $c$ 共轭回来，再乘 $z$ 的根商 $a$。根商的映射、共轭及乘法公式给出新根商 $c\sigma(D_q)c^{-1}a$。从 $N_{q+1}(c)=c\sigma(N_q(c))$ 及对 $a^{-1}c$ 的同一后继公式，得新根商正是 $D_{q+1}$。多项式求值同样按共轭化为可逆因子的积。取 $q=p$，根商的唯一性使 $D_p$ 等于假设中的根商 $\gamma$，即 $N_p(c)=\gamma N_p(a^{-1}c)$。 [根商的共轭公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l129-uisrootquotient_conj) · [根商的存在唯一性](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l136-uexistsunique_isrootquotient) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=162#L155)
