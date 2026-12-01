# 分裂素位的 Hecke 匹配与扭转权迹

### L23 IsStep.isNormRoot_of_one_side

设 $T$ 与其共轭不交，$W$ 是底下有限位属于 $T$ 的上方位点集合。按定义 $B=\mathrm{placesAbove}(T)=W\cup\overline W$。假设 $z$ 在 $W$ 外等于常数多项式 $1$，且在 $W$ 内逐处有 $P\mid\mathrm{Nm}\,z-X$。系数逐处分解给出 $(1-1_B)z=1-1_B$。设酉矩阵 $g$ 的特征多项式是 $P$。在 $W$ 上，Cayley–Hamilton 给出 $(\mathrm{Nm}\,z)(g)$ 的局部值为 $g$ 的分量。在 $W$ 外，$\sigma$ 保持底下有限位，故范数中每个因子都求值为 $1$。因此 $(\mathrm{Nm}\,z)(g)=\mathrm{cutGL}(1_W)(g)$ 可逆。 [上方位点集合的定义](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l111-placesabove)

由多项式求值的可逆性判据，$P$ 与 $\mathrm{Nm}\,z$ 互素。范数是 $p>0$ 个因子的积，首项为 $z$，故 $P,z$ 也互素。将 Bézout 恒等式代入任一满足 $P(M)=0$ 的方阵 $M$，给出 $z(M)$ 的左逆，其行列式于是为单位 $d$。在 $W$ 外 $z(M)=1$，所以 $d$ 的局部值为 $1$。在 $W$ 内，从上方位点嵌入的单分量 idèle 取范数后落入底下位点的局部嵌入，假设 $h_D$ 使 $\mu$ 在该局部群上平凡。因而 $d$ 的每个单分量 idèle 都属于闭子群 $\ker(\mu\circ\mathrm{Nm})$，闭性给出 $d$ 也在核中。 [多项式求值的可逆性判据](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l37-isunit_aeval_iff_iscoprime) · [由局部分量判定闭子群成员](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l84-mem_of_locidele_mem)

对 $a=1+1_B(g-1)$ 检查范数根的矩阵关系 $a(\mathrm{Nm}\,z)(g)^*=(\mathrm{Nm}\,z)(g)$。在 $W$ 上，范数的本地分量是 $g$，而星号取来自共轭素位的分量 $1$。在 $\overline W$ 上，范数分量是 $1$，而其星号分量是 $g^{-1}$，由酉性得等式。在 $B$ 外全是 $1$。最后，对任意满足根商关系的 $\gamma,a$，在 $W$ 上求值。由于该素位在 $B$ 内，而共轭素位也在 $B$ 内且不落在 $T$ 上，$(1_B z)(\gamma)^*$ 的本地分量为 $1$，于是 $a_u=z_u(\gamma_u)$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=44#L23)

### L46 heckeSplit_comp_baseChangeGf

设从 $E_{u.\mathrm{below}}$ 到 $E'_u$ 的局部映射满射，且 $x$ 在 $u$ 处球面不动，并被同一纤维内除 $u$ 外的位点所支撑的元素固定。局部映射在一般线性群上也满射，最大紧子群的逆像由局部整数性判据给出。对任一局部矩阵，基变换后的 adelic 嵌入与在 $u$ 处嵌入其局部像的相差因子，在 $u$ 与共轭位的分量均为 $1$，并支撑于同一纤维中除 $u$ 外的位点及其共轭。因此两矩阵在 $x$ 上作用相同。选 $u$ 处一致化元的原像，以之比较归一化赋值，得到基本双陪集示性函数也由局部映射拉回。Hecke 算子的拉回公式于是给出所求等式。 [最大紧子群的局部逆像](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l135-locmap_mem_kw) · [Hecke 算子的拉回公式](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l72-heckefun_comp) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=54#L46)

### L61 exists_hecke_stable_matching

设 $E'/E$ 为扩张步，$\sigma\ne1$，$S$ 由分裂且满足匹配条件的底下位点组成。从 $E'$ 中底下位点属于 $S$ 的素位选 $V$，使每个出现的无序对 $\{w,\bar w\}$ 恰选一个提升。置 $T=\mathrm{below}(V)$，$A=\mathrm{below}^{-1}(T)\setminus V$。每个 $T$ 中的位点在 $V$ 中恰有一个提升，且 $T$ 与其共轭不交。上方酉性使 $B=\mathrm{localLevel}(V)\cap\mathrm{localLevel}(A)$，因为共轭两处的最大紧条件等价。取 $St$ 由所有形如 $(F\circ\mathrm{baseChangeGf},\,1_{\mathrm{localLevel}(A)}F)$ 的对组成，其中 $F$ 在左右均为 $\mathrm{localLevel}(V)$ 不变。取 $F=1_{\mathrm{localLevel}(V)}$，局部最大紧条件的拉回表明在同一底下位点上方检验一处等价于检验所有处，因而得到两个层级示性函数。 [分裂位的匹配条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l79-ismatched)

$\sigma$ 的幂穷尽 Galois 群，它在同一纤维上传递，而匹配条件保证非平凡幂移动纤维内每个位点。于是位于 $T$ 上的每条轨道恰有一个位点在 $V$。局部映射保持最大紧子群，故 $B$ 在 $\sigma$ 下稳定。第二个函数在 $B$ 下双不变，因此也扭共轭不变。令 $z=1+1_V(X-1)$。在 $T$ 上方每一处，$\mathrm{Nm}\,z$ 的因子恰有一个是 $X$，其余为 $1$；在 $T$ 外 $z=1$。单侧范数根引理给出所需的根。在 $V$ 上根商 $a$ 等于 $\gamma$；在 $A$ 上 $a=1$，因为 $z$ 在 $A$ 及其共轭都取 $1$。若 $g$ 的基变换为 $\gamma=\mathrm{Nm}(a)$，则 $a$ 处的层级示性函数为 $1$，且 $F(a)=F(\gamma)$，因为 $\gamma^{-1}a$ 在 $V$ 处为 $1$。若 $\mathrm{Nm}(\delta)=\gamma$ 且第二个函数在 $\delta$ 非零，则 $\delta$ 在 $A$ 满足最大紧条件。对 $V$ 的分量，$\delta$ 的每个非平凡 $\sigma$ 移位来自 $A$，故移位也满足最大紧条件。按次序写 $\mathrm{Nm}(\delta)$ 为 $\delta$ 乘以剩余移位的积，所以在 $V$ 上 $a^{-1}\delta$ 是该剩余积的逆，在 $A$ 上就是 $\delta$。于是 $a^{-1}\delta\in B$。 [Galois 群由幂枚举](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l90-bijective_pow_gal) · [单侧范数根及根商](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean#l23-isstepisnormroot_of_one_side)

给定 $w\in S$，在 $V\cup\overline V$ 中取落在 $w$ 上的 $u$，将 $F$ 换成 $T_{u,j}F$。局部 Hecke 的有限平移和与右平移交换。对 $\mathrm{localLevel}(V)$ 的左平移，酉性使群元素在 $u$ 的分量落在最大紧子群，故球面算子也与该左平移交换。因此新函数仍双不变。$u$ 处局部群的嵌入支撑于 $u$ 和共轭位，故落在 $\mathrm{localLevel}(A)$，乘该层级示性函数与 Hecke 作用交换。局部基变换的满射性可把任意局部值 $y$ 放在 $u$ 的阿代尔分量上、其余分量置 $1$，取阿代尔范数构造原像。取 $u$ 分量时，所有非恒等共轭因子都为 $1$。同一纤维内除 $u$ 外的支撑因子的相应局部嵌入在 $V$ 的分量为 $1$，故左平移固定 $F$。由分裂 Hecke 作用的基变换公式及等变性，$(T_{u,j}F)\circ\mathrm{baseChangeGf}=T_{w,j}(F\circ\mathrm{baseChangeGf})$。所以同时作用于一对函数仍得到 $St$ 中的元素。 [球面算子与左平移交换](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l72-heckesplit_comm_of_atplace_mem) · [分裂 Hecke 作用的基变换公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean#l46-heckesplit_comp_basechangegf) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=112#L61)

### L123 Weight.baseChange

在 $E'$ 的每个无穷位上，将该无穷位沿 $E\to E'$ 限制到 $E$，分别取 $\kappa$ 在那里指定的列数和行列式指数。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=124#L123)

### L129 exists_twisted_weightRep_trace

设 $E'/E$ 的 Galois 次数 $q=[E':E]$ 为素数，$\sigma\ne1$，两边 CM 型相容。于是 $\{\sigma^l:0\le l<q\}$ 枚举 Galois 群。对 $E$ 的每个无穷位 $v$，选其 CM 嵌入的共轭嵌入的一次提升。按 CM 型相容性，上方在 $v$ 处的选定共轭嵌入与该提升限制一致，故是该提升与某个 $\sigma^l$ 的复合。上方无穷位送到 $(l,v)$，因为同一嵌入确定同一无穷位，所以单射。无穷位不分歧的计数公式给出两边等势，故为双射。

按此双射重排 Weyl 基向量。令 $G_l(\delta)$ 为每个 $v$ 处用所选提升复合 $\sigma^l$ 求值所得的原权矩阵。Weyl 作用矩阵的张量乘积公式表明，重排后 $\rho(\delta)$ 的矩阵项是各 $G_l(\delta)$ 对应项的乘积。令 $s$ 将第 $l+1$ 个张量因子移入第 $l$ 个位置，下标取模 $q$。因 $G_l(\omega\delta)=G_{l+1}(\delta)$ 且 $\sigma^q=1$，直接比较矩阵项给出 $s\rho(\delta)=\rho(\omega\delta)s$。 [标准空间的权表示](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l105-stdspace_weightrep_apply) · [Schur 矩阵项的乘积公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l174-schur_apply_eq_prod)

取迹时，循环置换使第 $l$ 个矩阵的一个指标与相邻因子的指标相同。因此按有限指标求和，得到 $\operatorname{tr}(s\rho(\delta))=\operatorname{tr}(G_0(\delta)G_1(\delta)\cdots G_{q-1}(\delta))$。这个求和恒等式可按因子数归纳，用 mul_apply 展开矩阵乘法，用 Fintype.sum_prod_type_right 把对指标组的和逐项展开。各 $G_l(\delta)=G_0(\omega^l\delta)$，故积是 $G_0(\mathrm{Nm}_\omega(\delta))$。若该范数为 $j\gamma$，提升嵌入限制回 $E$ 就是原来的嵌入，所以 $G_0(j\gamma)$ 的迹等于权 $\kappa$ 在 $\gamma$ 处的字符。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=161#L129)
