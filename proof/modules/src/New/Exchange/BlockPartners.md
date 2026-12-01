# 局部相配数据与分块矩阵

给定可逆补全，取其前列与逆矩阵的末行，得到两种数据的评价点。先沿局部基变换求和，再比较这两个评价值，可以把关于两份数据的等式写成只依赖其中一份的线性关系。

### L20 exists_common_coset_reps

记 $K=\mathrm{GL}_b(\mathcal O)$，其中 $\mathcal O$ 为半局部域积的整子环。对每个右陪集 $q\in\mathrm{GL}_b(F)/K$，用 Smith 标准形的推论选代表 $r_q$，使 $r_q$ 对称。逆转置 $g\mapsto(g^{\mathsf T})^{-1}$ 是保持 $K$ 的自同构。因此 $r_q^{-1}=(r_q^{\mathsf T})^{-1}$ 也给出全体陪集的代表，允许重新编号。

对有左逆的 $y$，可沿其列空间选基，使某个 $yu$ 为本原整矩阵。本原表示整列有整左逆。于是 $yv$ 本原等价于 $u^{-1}v\in K$，因为改变本原整基恰由 $K$ 给出。用两套代表分别得到唯一的 $q$。在有限支撑的陪集函数上，求和是一个线性泛函，可经线性对偶的延拓扩张到所有函数。将 $f$ 先沿 $q\mapsto r_q$ 拉回，再作用这个泛函，得到 $\ell$，其在有限支撑情形等于所给的和。[对称代表的构造](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l117-exists_invtransposegl_inv_eq) · [Lean 源码 · 两套代表与线性泛函](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=29#L17)

### L33 localSection

对矩阵 $y$ 和函数 $\Psi$，先形成 $g\mapsto\chi(\det g)\Psi(yg)$，再作用 L20 的 $\ell$。有限支撑时，它就是 $\sum_q\chi(\det r_q)\Psi(yr_q)$。构造对 $\Psi$ 线性。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=34#L31)

### L39 matchingPairs

取两份局部常值、紧支撑数据，第一份 $\Phi$ 支持在有右逆的行矩阵上，第二份 $\Psi$ 支持在有左逆的列矩阵上。对可逆补全 $k$，令 $x_k$ 为其逆矩阵的末行块，$y_k$ 为前列块。要求

$$
\breve\Phi(x_k)=\chi(\det k)\breve\Psi(y_k),
$$

其中两侧是 L33 的局部截面，行数据经转置后套用定义。各条件线性，所以全体相配对构成子空间。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=41#L36)

### L44 mul_firstCols

取 $gk$ 的前列只需用 $g$ 左乘 $k$ 的前列。这是矩阵乘法对每一列的定义。[Lean 源码 · 等式](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=44#L43)

### L46 matchingPairs.translate_mem

给定 $g$ 可逆，用 $\Phi'(x)=\chi(\det g)\Phi(xg)$ 和 $\Psi'(y)=\Psi(g^{-1}y)$ 平移数据。可逆线性换元保持局部常值性、紧支撑及矩阵的左右可逆性。且 $x_k g=x_{g^{-1}k}$，$g^{-1}y_k=y_{g^{-1}k}$。局部截面与这两个换元相容，所以相配等式可在 $g^{-1}k$ 处应用。提出的因子 $\chi(\det g)$ 与 $\chi(\det(g^{-1}k))$ 相乘为 $\chi(\det k)$，得到平移后仍相配。[Lean 源码 · 重编号与行列式相乘](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=51#L46)

### L55 localSection_of_primitive

若 $y$ 有左逆，取 L20 中唯一使 $yr_q$ 本原的 $q$。当 $\Psi$ 支持于本原矩阵时，L33 的陪集和只有这一项可能非零。令 $g=r_q$，得到 $\breve\Psi(y)=\chi(\det g)\Psi(yg)$，且这个 $g$ 对所有此类 $\Psi$ 通用。[Lean 源码 · 取唯一一项](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=58#L53)

### L60 TameLocalChar.isClopen_primitive

本原整列矩阵正是整一般线性群元素的前列块。整群紧，连续取块的像紧，在 Hausdorff 矩阵空间中闭。每个本原矩阵又有相应的标准列数据在该点非零。其数据局部常值，非零集开，并全部由本原矩阵组成。因此每个本原点都有本原的开邻域，得到集合也是开集。[Lean 源码 · 紧像与列数据的非零开集](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=65#L60)

### L70 matchingPairs.exists_linear_factor

设 $\Lambda$ 是定义在全体函数上的线性映射，且对支撑在有右逆行矩阵上的 Schwartz–Bruhat 函数 $\Phi$ 满足 $\chi(\det g)\Lambda(\Phi(g\,\cdot))=\Lambda(\Phi)$。对每个转置本原的 $x$ 选择 $k_x$ 使 $x=x_{k_x}$。给定 $\Psi$，定义一个函数，在这些点取 $\chi(\det k_x)\breve\Psi(y_{k_x})$，其余处取零。对此函数作用 $\Lambda$ 得 $T(\Psi)$，它随 $\Psi$ 线性。若 $(\Phi,\Psi)$ 相配，该函数恰是 $\breve\Phi$ 在转置本原集合上的截断。

在 $\Phi$ 的非零支撑上，按使 $x^{\mathsf T}r_q^{-1}$ 本原的唯一 $q$ 作分割。各部分在开闭集合上截断，故是 Schwartz–Bruhat 数据。非零集合因局部常值而闭，又包含于紧支撑，因此有限子覆盖给出有限多个 $\Phi_q$。用等变性把 $\Lambda(\Phi_q)$ 写成 $\chi(\det r_q)\Lambda(\Phi_q(r_q^{\mathsf T}\,\cdot))$。换元后的支撑只含转置本原矩阵。在这些点逐项比较，这些函数的加权和就是 $\breve\Phi$ 的截断。线性性给出 $T(\Psi)=\Lambda(\Phi)$。 [两套陪集代表及唯一性](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l20-exists_common_coset_reps) · [本原矩阵集合开闭](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l60-tamelocalcharisclopen_primitive) · [Lean 源码 · 构造因子、有限支撑分割与换元](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=89#L67)

### L94 partner_block

将 $x=(x_1,x_2)$、$y=\binom{y_1}{y_2}$ 按块分开，其中 $x_2,y_1$ 为方块。给定函数 $f$，定义

$$
\Phi(x)=\chi^{-1}(\det x_2)f(x_2^{-1}x_1),
\qquad
\Psi(y)=\chi^{-1}(\det y_1)f(-y_2y_1^{-1}).
$$

若左值非零，则 $x_2$ 可逆，可用 $\begin{pmatrix}I&0\\ x_1&x_2\end{pmatrix}^{-1}$ 补出 $x$；若右值非零，则 $y_1$ 可逆，可用 $\begin{pmatrix}y_1&0\\y_2&I\end{pmatrix}$ 补出 $y$。

对同一个 $k$ 的两块，有 $x_ky_k=0$。把选择前坐标的行块叠在 $x_k$ 上并右乘 $k$，比较两边行列式得 $\det(x_2)\det k=\det(y_1)$。所以两方块同时可逆或同时不可逆。后一情形的两个角色因子都为零。前一情形的零乘积等式给 $x_2^{-1}x_1=-y_2y_1^{-1}$。结合行列式等式，得到 $\Phi(x_k)=\chi(\det k)\Psi(y_k)$，因此两数据相配。[Lean 源码 · 补全及互补块恒等式](/?file=src%2FNew%2FExchange%2FBlockPartners.lean&view=source&end=108#L91)
