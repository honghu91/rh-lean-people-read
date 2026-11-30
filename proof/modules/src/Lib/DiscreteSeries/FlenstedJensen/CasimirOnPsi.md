# 离散系列系数的 Casimir 特征值

### L13 exists_equiv_fin_lt_iff

若有限指标上的 $l$ 单射，就可按 $l$ 的大小给指标排序。这给从 $\operatorname{Fin}(N)$ 到原指标集的双射，而且 $a<b$ 恰对应 $l(e(a))<l(e(b))$。 [Lean 源码 · 由有限线性序取顺序同构](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=15#L13)

### L21 casimir_dsCoeffSmooth

设 $\lambda$ 满足间距条件。固定酉元 $g$，令 $a$ 为它按符号划分后的块对角部分。对邻近的酉元 $y$，$a^{-1}y$ 的 Hermitian 实部仍正定，因此在系数的 Flensted–Jensen 积分中可以使用同一个 $a$。设 $\mu=\lambda+\rho$、$\Lambda=\mu-2\rho_c$。将被积函数视作取值于 $C(K,\mathbb C)$ 的局部解析函数 $F$，其在 $k$ 的值是

$$
F_k(y)=\frac{m_\Lambda(ak)\overline{m_\Lambda(k)}}{m_{-\mu}(k^{-1}a^{-1}yk)} .
$$

从解析族取一个邻域内相等的全局光滑延拓。于是 $\psi_\lambda$ 在 $g$ 附近等于 $F$ 施加连续线性泛函 $c_\Lambda^{-1}\int_K$ 的结果。右导数可与这个线性泛函交换，只需逐 $k$ 检查 $F_k$ 的 Casimir 方程。 [分解无关性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l121-dscoeff_eq_flenstedjensen) · [右导数可移过连续线性映射](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l104-rightderiv_comp_clm) · [Lean 源码 · 在邻域内固定分解并取紧群积分泛函](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=36#L21)

在 $g$ 的局部函数芽上，用右导数给 Lie 代数作用。固定 $k$，改用共轭后的方向 $X\mapsto kXk^{-1}$。若 $B$ 是顺序 $l$ 的可逆三角矩阵，右乘 $kBk^{-1}$ 使分母的矩阵右乘 $B$。权 $-\mu$ 对此顺序优势，因而分母乘 $\operatorname{diagChar}_{-\mu}(B)$，$F_k$ 自身乘 $\operatorname{diagChar}_{\mu}(B)$。在矩阵单位方向求导，得到对角算子作用为 $\mu_i$，且所有 $l_i<l_j$ 的非对角提升方向消去该函数芽。这正是全紧符号下、参数 $-l$ 的最高向量条件。 [三角变换律的导数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l21-fderiv_eq_of_borel_equivariant) · [Lean 源码 · 在函数芽上验证最高向量条件](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=47#L37)

全 Casimir 对共轭作用不变，故可用最高向量的特征值公式。因正根顺序取反，特征值为

$$
\sum_i\mu_i(\mu_i-2\rho_i)=\|\lambda\|^2-\|\rho\|^2 .
$$

它与 $k$ 无关。对每个 $k$ 取同一个等式，再经积分泛函，得到 $\Omega\psi_\lambda=(\|\lambda\|^2-\|\rho\|^2)\psi_\lambda$。 [全 Casimir 的共轭不变性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l68-glmodulecasimirk_one_adtwist) · [最高向量的特征值](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l163-hcparamiskhighestcasimirk_eq_smul) · [Lean 源码 · 比较两种特征值写法并积分](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=42#L33)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean&view=source&end=47#L21)
