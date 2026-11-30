# 为有限多个行同时选反圆分扭转

### L14 exists_mFoldTwist_selmerLengthLe

给定有限多个行表示 $R_i$ 及截断模数 $\ell^M$，记 $c_\ell=v_\ell(D.\mathrm{chosenGroupOrder})+2^{-\ell}$。目标是找同一个反圆分扭转，使它的前 $D.m$ 个正次幂都满足三项条件：辅助位点的局部赋值和 $\le c_\ell$，各 $R_i$ 的截断 Selmer 模的归一化长度 $\le(10D.f\,\operatorname{rank}R_i+1)c_\ell$，每个分歧 $L$ 值比的逆的 $\ell$ 进范数 $\le\exp(9c_\ell\log\ell)$。 [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FTwistForRows.lean&view=source&end=19#L8)

选一个不在 $\ell$ 之上的指定有限位点 $w$。对每个分歧对及符号构造相应的 $L$ 值族。该族的辅助特征在 $w$ 的温和生成元处有赋值预算 $v_\ell(\mathrm Nw-1)\le c_\ell$。对各个行表示取满足平衡条件的格。由于指标有限，可以同时扩大系数环，令所有行的格及预算条件都成立。平衡条件连同 $w$ 和其共轭位点上矩阵差的行列式给预算 $10D.f\,\operatorname{rank}R_i\,c_\ell$。 [Lean 源码 · 同时准备行与值族](/?file=src%2FNew%2FSelmer%2FTwistForRows.lean&view=source&end=27#L20) · [行平衡性的证明](/proof/notes?file=src%2FNew%2FSelmer%2FRowBalanced.lean#l124-isroweventually_isbalanced) · [值族提供的赋值界](/proof/notes?file=src%2FNew%2FSelmer%2FValueFamilies.lean#l111-exists_isfamily)

应用有限族的反圆分扭转引理，取附加预算 $\eta=c_\ell>0$。所得同一 $\psi$ 的每个规定次幂都是辅助扭转，Selmer 模的归一化长度增加至多 $c_\ell$，$L$ 值估计增加至多 $8c_\ell+c_\ell$。用局部 Artin 对应把 $\psi$ 写成一个温和特征的逆 avatar。幂运算与这个对应交换。若某一规定次幂在某个辅助位点变为平凡，则该位点生成元对 $\psi^n-1$ 的赋值为无穷，与有限总预算矛盾。因此该特征的每个规定次幂都具备所需局部模数，可组成 $D.\mathrm{MFoldTwist}$。把 $L$ 值的赋值不等式写成范数不等式即得第三项。 [反圆分扭转引理的证明](/proof/notes?file=src%2FNew%2FSelmer%2FTwistTheorem.lean#l103-exists_anticyclotomic_twist) · [Lean 源码 · 将各幂识别为所需扭转](/?file=src%2FNew%2FSelmer%2FTwistForRows.lean&view=source&end=43#L28)

最后核对归一化长度估计采用的晶体关系。扩大系数到 $O'$ 后，行格和标量见证一并映过去。扭转在 $\ell$ 上的分解群为平凡，所以该处的晶体条件来自换系数前同一个行表示。对任一 $O$-线性函数 $O'\to O$，逐坐标应用它可以把新格的晶体余循环送回旧格。旧晶体关系在所有这些函数下都为零，而对偶函数分离点，故旧关系的换系数也由新晶体关系蕴含。因此定义中要求的新 Selmer 模包含于扭转引理已控制的 Selmer 模中，其归一化长度至多原预算。标量点的零条件和 $y-1$ 为单位也在换系数后保留。 [Lean 源码 · 比较换系数后的晶体关系](/?file=src%2FNew%2FSelmer%2FTwistForRows.lean&view=source&end=59#L44)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTwistForRows.lean&view=source&end=59#L14)
