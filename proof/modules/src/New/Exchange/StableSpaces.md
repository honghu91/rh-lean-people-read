# 由一个标准数据生成所有相配数据

这里的空间 $P$ 由有限端数据组成，并在局部一般线性群的平移下稳定。证明先对标准数据的平移作紧群平均，再用有限 Fourier 和从中心系数的消失构造所需标准数据。

### L15 IntegralFrame.exists_stdRowDatum_eq_stdDatum

整标架的列矩阵 $[K,I,L]$ 和逆行块都整。把固定行块 $L'$ 与变量行块 $X$ 叠成方阵，再右乘该标架。因为 $L'K=L'I=0$、$L'L=I$，重排行后其行列式等于 $\det(X[K,I])$ 乘一个固定整单位。在整矩阵上的可逆条件由此相同，驯角色的逆值只差一个模为 $1$ 的固定数。将此数提出，得到标准行数据是指定标架的标准 datum。[整标架的块恒等式](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean#l147-integralframeblocks_spec "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 比较两种行数据](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=21#L15)

### L29 partner_mem_of_stdColDatum

设 $P$ 是 $\mathrm{GL}_n(F)$ 稳定的 Schwartz–Bruhat 子空间，且含有 $p(y)=r(y)\Psi_s(y)$，其中 $s$ 整、$r$ 取自然数值，$\Psi_s$ 是标准列数据。假设有整矩阵 $x$ 使 $sx=I$ 且 $r(x)>0$。目标是任意局部常值的相配列数据 $\Psi$ 都属于 $P$。

由整配对到局部配对的引理，$\Psi$ 紧支撑且局部常值。因此可选 $t=\varpi^c$，使它在加上任意 $t$ 倍整矩阵时不变。置

$$
d=t^{-1}\big(I-(1-t)xs\big).
$$

由 $sx=I$ 知 $d$ 在 $x$ 的像上为恒等，在 $\ker s$ 上乘 $t^{-1}$，所以可逆且 $dx=x$。令 $K=\mathrm{GL}_n(\mathcal O)$。若 $p(dky)\ne0$，则 $Z=dky$ 整，$m=sZ$ 是整可逆矩阵。用 $d^{-1}=tI+(1-t)xs$ 得

$$
y=k^{-1}x m+t k^{-1}(Z-xm).
$$

于是 $y$ 整，又因 $sd=s$，有 $sky=m$。所以 $m^{-1}sk$ 是整左逆，$y$ 本原。小平移不变性和相配列数据的右作用公式给 $\Psi(y)=\chi(\det m)^{-1}\Psi(k^{-1}x)$。另一方面 $p(Z)=r(Z)\chi(\det m)^{-1}$，其模为 $r(Z)$。因此对每个 $k,y$，

$$
\Psi(k^{-1}x)p(dky)=|p(dky)|\Psi(y).
$$

[整配对数据的紧支撑和局部常值性](/proof/notes?file=src%2FNew%2FExchange%2FPartnersMatch.lean#l14-ispartnermem_matchingpairs) · [Lean 源码 · 小平移、矩阵 $d$ 与角色关系](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=51#L29)

在 $K$ 上积分。当 $\Psi(y)\ne0$ 时，$y,x$ 都是整本原列，$K$ 在这些列上传递。Haar 换元给 $\int_K|p(dky)|\,dk=\int_K|p(dkx)|\,dk=:A$。在 $k=1$ 处 $p(dx)=p(x)\ne0$，故 $A>0$。当 $\Psi(y)=0$ 时，逐点等式两边已为零。所以积分恒为 $A\Psi(y)$。积分左侧的各向量是 $p$ 的平移乘标量，都在 $P$ 中。它们随紧群参数局部常值，因此积分是有限线性组合，属于 $P$。消去 $A$ 得 $\Psi\in P$。[紧群上的局部常值积分](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l37-integral_mem_of_islocallyconstant) · [Lean 源码 · 非零平均与稳定子空间](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=50#L37)

### L57 IntegralFrame.partner_mem_of_unimodular_vanishing

设 $s=K'$，并记剪切数据 $S_z(y)=\Psi_s(y+Lzsy)$。假设所有 $S_z$ 在 $M$ 内，并且，如果一个 $M$ 中的向量被所有指定的线性系数 $\Lambda$ 消去，它就属于稳定空间 $P$。指定的系数满足 $\Lambda(S_z)=\psi(\operatorname{tr}(Tz))\Lambda(S_0)$，且当 $T$ 本原时 $\Lambda(S_0)=0$。这里 $\psi$ 的导体为 $\mathcal O$。

取剩余环 $R=\mathcal O/\varpi\mathcal O$，用 $\eta$ 表示整单位上 $\chi^{-1}$ 的剩余环角色，并选矩阵提升 $r\mapsto\widetilde r$，其中 $I$ 提升到 $I$。构造

$$
U=\sum_{r\in\operatorname{Mat}_b(R)}\eta(\det r) S_{\varpi^{-1}\widetilde r}\in M.
$$

若 $\Lambda(S_0)\ne0$，由于整参数的剪切保持 $S_0$，用单条目整剪切得到 $\psi(T_{ij}a)=1$ 对所有 $a\in\mathcal O$ 成立，故 $T$ 每项整。当 $\overline T$ 可逆时，$T$ 本原，原假设给 $\Lambda(S_0)=0$。当 $\overline T$ 不可逆时，$\Lambda(U)$ 是 $\Lambda(S_0)$ 乘行列式角色在该频率的矩阵 Gauss 和。其 Fourier 变换只支持于可逆矩阵，故为零。因此所有指定的系数都消去 $U$，从而 $U\in P$。[矩阵 Gauss 和的支撑](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l73-matrix_gauss_sum) · [Lean 源码 · 构造有限和并消去系数](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=80#L57)

沿标量 $-\varpi^{-1}$ 平移 $U$，记 $p(y)=U(-\varpi^{-1}y)\in P$。若某个求和项非零，令 $Z=-\varpi^{-1}y-\varpi^{-2}L\widetilde r sy$、$m=sZ=-\varpi^{-1}sy$，其中用到 $sL=0$。此时 $Z$ 整，$m$ 与 $r$ 可逆，且 $y=L\widetilde r m-\varpi Z$。因此 $y$ 整，$L'y$ 的约化等于 $r\overline m$。该项的角色系数 $\eta(\det r)\chi(\det m)^{-1}$ 等于 $\chi(\det L'y)^{-1}$。故 $p(y)$ 等于 $\Psi_{L'}(y)$ 乘以非零项的自然数计数。取 $x=L-\varpi K$，有 $L'x=I$。此处取 $r=I$ 得 $Z=K$ 和 $m=I$，所以这一项非零。标准列数据的生成引理于是给出 $\Psi\in P$。 [从一个标准列数据生成相配数据](/proof/notes?file=src%2FNew%2FExchange%2FStableSpaces.lean#l29-partner_mem_of_stdcoldatum) · [Lean 源码 · 平移后按非零项计数](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=88#L68)

[Lean 源码](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=88#L57)
