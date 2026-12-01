# 混合模型的局部切片与 theta 积分

### L16 realSlice

对适配分解 $D:X\supset W_1$，给定阿代尔矩阵 $x$，将其向量化并取各无穷分量。用这些分量作为混合模型的实参数，取实 Fock 数据的切片，得到余空间与 $V$ 的配对所用的实 Fock 数据。这是连续线性映射。 [Lean 源码 · 用 $x$ 的无穷分量作为切片坐标](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=19#L14)

### L24 lineTermReal

两个原空间各分出一条各向同性直线。由直线零项展开，选择相应的适配混合模型。给定各无穷位的 $a_v\in\mathbb C$，在最后一个切片坐标取 $a_v$，其余坐标均取零。对实 Fock 数据取此切片，所得连续线性映射就是直线零项的实部分。 [两种混合模型中的直线零项展开](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l194-tsum_lineterm) · [Lean 源码 · 使用直线项对应的切片并限制参数坐标](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=28#L21)

### L37 atPlaces_star

标准有限酉群矩阵满足 $g^{-1}=g^*$. 逐项先取共轭再在 $P$ 的位点求值，最后转置，就等于在 $P$ 求值 $g^{-1}$。不取共轭时，逐项求值本身就是定义的 $g$ 的局部矩阵。 [Lean 源码 · 对 $g^*=g^{-1}$ 逐项求值](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=39#L36)

### L42 ReadsAt.isSchwartzBruhat

设连续映射 $\pi$ 读取有限阿代尔在 $A$ 上的分量，$\sigma$ 是连续截面，满足 $\sigma\pi(x)=1_Ax$。局部 Schwartz–Bruhat 函数 $\phi$ 沿逐项的 $\pi$ 拉回后仍局部常值。这个函数只依赖 $A$ 上的分量。将 $\phi$ 的紧支撑经向量化与 $\sigma$ 映入阿代尔，得到控制 $A$ 分量的紧集。拉回函数若非零，$A$ 分量必在此紧集，故满足相对 $A$ 的 Schwartz–Bruhat 条件。 [引用定义 · 读取局部分量及截面](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean#l44-readsat) · [Lean 源码 · 用连续截面取得紧支撑界](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=45#L41)

### L49 thetaLarge

用实部 $v$、给定分歧位上的局部函数 $\Phi$ 和其余有限位的真空构成 Weil 向量。用相同的字符 $\nu^{-1}\upsilon_{U(1)}^{\lfloor n/2\rfloor}$ 作两侧的分裂扭转，其中 $n=\dim S$，再对 $[U(T)]$ 取 theta 积分。 [Lean 源码 · 指定两个分裂角色与局部数据](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=50#L47)

### L54 IsTargetBounded

当存在常数 $C$、指数 $B$ 使

$$
|\theta_{\alpha,\beta}^{S,T}(f)(g,h)|\le C\,\operatorname{ht}_S(g)^B
$$

对所有分裂字符 $\alpha,\beta$ 和两侧群变量 $g,h$ 成立时，称 $f$ 满足目标侧一致界。 [Lean 源码 · 高度幂上界的量词](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=54#L52)

### L56 exists_linear_thetaIntegral

在 $[U(T)]$ 上的可积函数构成复向量子空间，积分在该子空间上线性。取一个代数补空间，在补空间上将积分定义为零，从而线性延拓到全函数空间。对每个 $g$，先取线性映射 $f\mapsto[h\mapsto\theta_{\alpha,\beta}^{S,T}(f)(g,h)]$，再与这个延拓复合。按所有 $g$ 合在一起，所得算子对 $f$ 线性。

若 $f$ 满足目标侧一致界，固定 $g$ 时，被积函数界为常数 $C\,\operatorname{ht}_S(g)^B$。商测度有限且核可测，所以它可积。延拓此时与原积分一致，因此得到在这些 $f$ 上等于 theta 积分的线性算子。 [数学证明 · 酉群商测度有限](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l129-spaceisfinitemeasure_quotmeasure) · [Lean 源码 · 延拓积分并在目标有界数据上验证一致性](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=60#L56)

### L62 分歧位局部域乘积的非平凡性

分歧位集非空，选其中一位。对应局部域中 $0$ 和 $1$ 不同，故整个局部域乘积中零元和单位元也不同。 [Lean 源码 · 由一个非平凡分量得到非平凡积](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source#L62)

### L66 ReadsAt.pairWeil_localDatum_of_mem_Kf

设 $g,h$ 属于各自的有限标准紧群。它们保持有限真空，实向量也保持。局部因子由矩阵作用 $x\mapsto h^{-1}xg$ 拉回。该局部函数只读 $A$ 上的投影，因此逐项应用 $\pi$ 后，它变为 $\phi(\pi(h^{-1})\,\cdot\,\pi(g))$。配对的分裂角色另乘标量 $\alpha(\det h)\beta(\det g)^{-1}$，给出所需的局部 datum 恒等式。 [引用引理 · 有限紧群在局部函数上的作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l101-pairweil_name_of_mem) · [Lean 源码 · 分离局部函数、真空及行列式角色](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=69#L66)

### L71 thetaIntegral_pairWeil

写 $p=(p_S,p_T)$。表示的乘法律把 $\omega(p)f$ 的 theta 核在 $(g,h)$ 的值改为 $f$ 的核在 $(gp_S,hp_T)$ 的值。对常数函数 $1$ 的 theta 提升使用等变公式。公式中的 $h$ 右平移由商积分换元消去，故

$$
I(\omega(p)f)(g)=I(f)(gp_S).
$$

[引用引理 · theta 提升的等变性](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l73-thetakernellift_equivariant) · [Lean 源码 · 将常数函数代入提升公式](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=73#L71)

### L75 IsTargetBounded.isAutFunction_thetaIntegral

设 $f$ 满足目标侧一致界。在 $U(S)$ 的任一紧集上，紧集高度估计给出 $\operatorname{ht}_S(g)^B$ 的统一上界。核因而由一个常数控制，该常数在有限商测度上可积。核随 $g$ 连续，由控制收敛可知 theta 积分限制到任意紧集连续。群的拓扑由这些紧集上的限制决定，故该积分在全群连续。对有理左平移，核逐点不变，因此积分同样不变。 [紧集上的高度幂估计](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l41-spaceexists_mul_height_pow_le) · [theta 核的有理不变性](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l45-thetakerneltheta_rat_mul) · [Lean 源码 · 在紧集上应用控制收敛并继承有理不变性](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=79#L75)

### L81 ReadsAt.isTargetBounded

设实向量 $v$ 的每个加权范数有限，局部函数 $\phi$ 的支撑由转置后有左逆的矩阵组成。拉回到 $A$ 上仍满足相同的秩条件。对满秩局部数据的 theta 衰减定理取目标侧衰减指数 $0$，得上界 $C\,\mathrm{mom}_M(v)\operatorname{ht}_S(g)^B$，其中 $\mathrm{mom}_M(v)$ 有限。任意分裂角色只改变 theta 核的单位模标量，所以同一个界适用于所有字符。 [引用引理 · 满秩局部数据的 theta 衰减](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l141-pairtheta_decay_of_onto) · [Lean 源码 · 取零阶目标侧损耗并消去角色的模长](/?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean&view=source&end=84#L81)
