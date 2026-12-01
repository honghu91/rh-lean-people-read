# 有限矩阵 Fourier 反演、Gauss 和与张量复合

### L18 exists_primitive_residue_addChar

设 $\pi:\mathcal O\to R$ 满射，且 $\pi(x)=0$ 当且仅当 $gx\in\mathcal O$。假设 $\psi(t\,\mathcal O)$ 恒为 $1$ 当且仅当 $t\in\mathcal O$。若 $\pi(x)=\pi(y)$，则 $g(x-y)\in\mathcal O$，因而 $\psi(gx)/\psi(gy)=\psi(g(x-y))=1$。所以 $\psi(gx)$ 只依赖 $\pi(x)$，并由加法律得到剩余环上的加法字符 $\varphi$。若 $\varphi(\pi(x)\pi(s))=1$ 对全部 $s$ 成立，则 $\psi(gxs)=1$ 对所有 $s\in\mathcal O$ 成立，故 $gx\in\mathcal O$、$\pi(x)=0$。这就是 $\varphi$ 的本原性。 [Lean 源码 · 将字符下降到商环并验证本原性](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=24#L15)

### L31 matrixFourier

对有限交换环 $R$ 的矩阵函数 $f$，固定加法字符 $\psi$。在形状与输入矩阵相反的频率矩阵 $\rho$ 处，定义 $\widehat f(\rho)=\sum_v f(v)\psi(\operatorname{tr}(\rho v))$。取迹给出两个矩阵空间之间的双线性配对。 [Lean 源码 · 定义矩阵 Fourier 变换](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=32#L29)

### L36 IsPrimitiveMulChar

乘法角色 $\chi$ 的本原条件是，对每个非零 $a\in R$，某个 $1+ca$ 上的角色值同时异于 $0$ 和 $1$。值非零保证 $1+ca$ 为单位，异于 $1$ 则给出检测该非零方向的单位。 [Lean 源码 · 定义乘法角色的本原性](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=36#L34)

### L42 sum_addChar_dotProduct

分解 $\psi(z\cdot x)=\prod_i\psi(z_i x_i)$，将有限和按坐标拆成乘积。若 $z_i=0$，一维和为 $|R|$；若 $z_i\ne0$，本原性给某个平移使该和乘一个非平凡字符值，故和为零。只有 $z=0$ 时全部因子非零，其积为 $|R^{a}|$。 [Lean 源码 · 按坐标分解有限和并用一维字符正交性](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=46#L40)

### L48 sum_addChar_trace_mul

$\operatorname{tr}(\rho v)$ 是 $\rho^{\mathsf T}$ 和 $v$ 逐项向量化后的点积。向量化是索引双射，保持有限和及索引集大小。用 L42 得该字符的矩阵和在 $\rho=0$ 时等于矩阵总数，其余情形为零。 [Lean 源码 · 把迹字符化为向量点积字符](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=51#L48)

### L56 matrixFourier_matrixFourier

展开两次 Fourier 变换，对 $v$ 和中间频率 $\rho$ 的有限和交换次序。迹的循环性与字符的加法性将两个相位合成 $\psi(\operatorname{tr}(\rho(v+y)))$。L48 使内层和仅在 $v+y=0$ 时有贡献，贡献为频率矩阵空间的大小 $D$。故 $\widehat{\widehat f}(y)=D f(-y)$。 [数学证明 · 迹字符的正交性](#l48-sum_addchar_trace_mul) · [Lean 源码 · 合并相位并保留唯一的反向项](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=59#L53)

### L64 exists_sum_smul_addChar_trace_eq

对 $v\mapsto f(-v)/D$ 作一次 Fourier 变换，所得函数用作系数族 $c(\rho)$。再作一次变换时，L56 的负号和因子 $D$ 都被预先的变换消去，结果就是 $f$。这将 $f$ 表示成矩阵迹字符的线性组合。 [Lean 源码 · 用二次变换公式选取 Fourier 展开系数](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=66#L61)

### L73 matrix_gauss_sum

设 $\psi,\chi$ 分别为本原加法和乘法角色，方阵函数 $S$ 满足 $S(gd)=\chi(\det g)S(d)$ 对每个可逆 $g$ 成立。对 Fourier 变换中的矩阵作可逆左换元，得到

$$
\chi(\det g)\widehat S(yg)=\widehat S(y).
$$

若 $y$ 可逆，可取 $g=y^{-1}$，得到 $\widehat S(y)=\chi(\det y)^{-1}\widehat S(1)$。现设 $\widehat S(y)\ne0$。若有非零矩阵 $V$ 满足 $yV=0$，选非零条目 $V_{ij}$。本原性给出 $c$，使 $\chi(1+cV_{ij})$ 非零且异于 $1$。令 $g=1+c(Ve_j)e_i^{\mathsf T}$，秩一行列式公式给出 $\det g=1+cV_{ij}$ 为单位，故 $g$ 可逆，且 $yg=y$。等变式迫使 $\chi(\det g)=1$，矛盾。因此左乘 $y$ 单射，在有限矩阵环上也满射，故存在 $z$ 满足 $yz=1$。再由 $yzy=y$ 及单射性得 $zy=1$。所以 $y$ 可逆，证明了 $\widehat S$ 在所有不可逆矩阵处为零。

最后将 $\widehat S(y)$ 的完整公式代入在 $-I$ 处的二次 Fourier 反演。乘法单位的逆角色与加法负字符分别是原值的复共轭，所以得到

$$
\overline{\sum_y\chi(\det y)\psi(\operatorname{tr}y)}\,
 \widehat S(1)
=S(1)\,|\mathrm M_a(R)|.
$$

取 $S(y)=\chi(\det y)$，上式也给 Gauss 和平方模等于方阵空间的大小。 [数学证明 · 二次 Fourier 变换](#l56-matrixfourier_matrixfourier) · [Lean 源码 · 用秩一可逆扰动消去奇异频率，再在负单位处反演](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=85#L68)

### L89 compUpTo

给线性映射族 $L_i:M_i\to M_{i+1}$。步数为零时取 $M_0$ 的恒等映射，每增加一步就在左侧复合下一个 $L_i$。因此第 $j$ 步为 $L_{j-1}\circ\cdots\circ L_0$。 [Lean 源码 · 定义按步数递归的线性复合](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=90#L87)

### L96 exists_GL_smul_single

设 $v_j$ 为单位。将单位矩阵的第 $j$ 列换为 $v$，所得行列式为 $v_j$，因此矩阵可逆。先用交换矩阵将第 $i$ 个标准基向量送到第 $j$ 个，再作用换列矩阵，就把第 $i$ 个标准基向量送到 $v$。 [Lean 源码 · 用单位坐标选可逆换列并交换列位置](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=99#L94)

### L103 index_stabilizer_GL_vector

在有限域中，每个非零向量都有单位坐标，L96 说明所有非零向量都与同一个标准基向量同轨道。可逆作用保持非零，所以非零向量的轨道有 $|F|^n-1$ 个元素。轨道与稳定子陪集一一对应，故所求指数就是这个数。 [Lean 源码 · 识别非零向量轨道并应用轨道稳定子公式](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=107#L101)

### L115 TensorChain

从零步空间 $\mathbb C$ 开始，每一步在左侧张量 $S_j$。于是第 $j$ 步是按此括号约定形成的 $S_{j-1}\otimes\cdots\otimes S_0$。 [Lean 源码 · 递归构造复张量链](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=115#L113)

### L119 TensorChain.pure

从标量 $1$ 出发，第 $i$ 步在左侧张量给定 $f_i$。对这些线性映射作 L89 的复合，便得到 $f_{j-1}\otimes\cdots\otimes f_0$。 [Lean 源码 · 将逐步取纯张量的线性映射复合](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=120#L117)

### L124 TensorChain.liftInPairs

给双线性映射 $b_i:S_i\times M_i\to M_{i+1}$。对 $s\in S_{2i},s'\in S_{2i+1}$，取线性算子 $b_{2i+1}(s')\circ b_{2i}(s)$。它对 $s,s'$ 双线性，故由张量积泛性质延到 $S_{2i}\otimes S_{2i+1}$ 的线性映射。 [Lean 源码 · 先复合线性算子，再按张量积泛性质延拓](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=125#L122)

### L129 TensorChain.lift

固定 $x\in M_0$。第零步将 $c$ 送到 $cx$。假设第 $j$ 步线性映射已构造，对 $s\in S_j$ 与旧张量 $t$，令新像为 $b_j(s,\operatorname{lift}_j(x)(t))$。这对二者双线性，所以扩张成下一张量空间上的线性映射。 [Lean 源码 · 在每步用双线性构造张量上的映射](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=130#L127)

### L134 TensorChain.lift_pure

对步数归纳。零步是 $1x=x$。增加下一纯张量因子时，L129 规定先取旧张量的像再施加 $b_j(f_j)$，正等于在线性复合后再加一步。 [Lean 源码 · 按步数归纳核对纯张量像](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=136#L132)

### L139 TensorChain.map

给每个 $S_i$ 上的端同态 $t_i$，在张量链的第 $i$ 步先把新向量改为 $t_i(s)$，再张量到已有结果左侧。用 L129 构造所有线性映射，得到各因子端同态的张量积。 [Lean 源码 · 用递归张量映射构造端同态](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=139#L137)

### L141 TensorChain.map_pure

将 L134 用于 L139 的逐步映射。每一步的纯因子变成 $t_i(f_i)$，所以整条纯张量被送到这些新因子的纯张量。 [Lean 源码 · 代入纯张量取值公式](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=141#L141)

### L143 TensorChain.pure_smul

假设 $g_i=c_i f_i$ 对 $i<m$ 成立。零步为空乘积。归纳时把新因子中的 $c_m$ 和旧张量的系数都用双线性提到外面，得到系数的乘积 $\prod_{i<m}c_i$。 [Lean 源码 · 逐步提出两个纯张量因子的标量](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=145#L143)

### L147 TensorChain.pure_congr

若前 $m$ 个对应因子相等，在 L143 取系数全为 $1$，得到两条第 $m$ 步纯张量相同。 [Lean 源码 · 取常数标量族为一](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=148#L147)

### L152 TensorChain.liftInPairs_pure

对双步数量 $p$ 归纳。零步两侧都是恒等。增加一对纯因子时，L124 对该纯张量的像恰是对应两个相邻单步算子的复合。用归纳假设和映射复合的结合律得到前 $2p$ 步的等式。 [Lean 源码 · 将每个双步展开成两个相邻单步](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=153#L150)

### L155 isUnit_of_mapMatrix

若逐项经环同态 $f$ 变换后的方阵可逆，其行列式为单位。行列式和逐项环映射交换，所以 $f(\det M)$ 为单位。局部环同态条件反映单位，故 $\det M$ 为单位，从而 $M$ 可逆。 [Lean 源码 · 用行列式与局部同态反映矩阵可逆性](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=157#L155)
