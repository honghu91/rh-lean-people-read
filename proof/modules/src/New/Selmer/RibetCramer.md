# 用两次伴随矩阵构造 Ribet 乘子

### L16 blockFlattenAlgEquiv

把外层矩阵的第 $i,j$ 块的内层 $a,b$ 条目，写到新矩阵的 $(i,a),(j,b)$ 位置。求积时外层和内层两个求和指标合成一对，故保持乘法。单位和标量矩阵也保持，得到代数同构。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetCramer.lean&view=source&end=18#L14)

### L27 amitsur_charpoly_mem_matrix

设 $\rho(w)$ 的特征多项式系数对所有 $w$ 都在基环的像中。先只取块矩阵的第 $q$ 个块行，其余块行置零。将此矩阵写成嵌入矩阵与该块行的乘积，交换两个矩形因子的次序后得到方阵 $\rho(P_{qq})$。行矩阵的特征多项式因此是 $\rho(P_{qq})$ 的特征多项式乘相应幂次的 $X$，其系数都在基环的像中。任意块矩阵由这些单块行矩阵加成。对它们生成的线性空间应用 Amitsur 的系数判据，得到一般块矩阵的特征多项式系数也属于基环的像。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetCramer.lean&view=source&end=35#L22)

### L40 exists_ribet_element_cramer

设群代数上的表示族为 $u_x$，特征多项式的系数族属于 $S$。把它们合成取值于函数环的矩阵表示 $\rho$。群元素张成群代数，故 Amitsur 判据把系数条件推广到每个群代数元素。令 $\beta(x)=\det u_x(V(w))$，第一次伴随矩阵引理给群代数中的 $\eta$，满足 $\rho(V(w))\rho(\eta)=\beta I$，且 $\beta\in S$。 [Lean 源码 · 群代数上的系数与第一次伴随](/?file=src%2FNew%2FSelmer%2FRibetCramer.lean&view=source&end=57#L37)

按假设，对每行 $M_p$ 写 $V(M_p)=r_p+m_p V(w)$，其中 $m_p\in\mathfrak a$，而 $r_p$ 属于所有右乘群元素的迹均落入 $\mathcal J$ 所生成的左模。对块矩阵 $M$ 用第二次伴随矩阵引理，得到 $W$ 及块行列式 $D\in S$，使表示下的 $WM$ 为 $D I$。记 $b=wW$ 为行向量。由于 $V$ 对群代数系数左线性，第二次伴随等式给出

$$
\rho\left(A V(w)\right)=\sum_p \rho(b_p r_p),\qquad
A=D\,1-\sum_p b_p m_p.
$$

置 $f(x)=\operatorname{tr}u_x(Ah)$。迹是特征多项式的一个系数取负号，故 $f\in S$。若 $u_x(mh)=0$ 对所有 $m\in\mathfrak a$ 成立，则 $f(x)=D(x)\operatorname{tr}u_x(h)$。 [Lean 源码 · 第二次伴随和乘子的取值](/?file=src%2FNew%2FSelmer%2FRibetCramer.lean&view=source&end=65#L58)

由第一次伴随和迹的循环不变性，

$$
\beta f=\operatorname{tr}\rho(\eta h A V(w))
=\sum_p \operatorname{tr}\rho(\eta h b_p r_p).
$$

每一项都在 $\mathcal J$。这是因为对 $r_p$ 的生成元可以把前面的群代数元素循环移到右边，再按群元素线性展开并用原迹条件。由此 $f\beta$ 落入迹理想。 [Lean 源码 · 两次伴随合成迹理想关系](/?file=src%2FNew%2FSelmer%2FRibetCramer.lean&view=source&end=75#L66)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetCramer.lean&view=source&end=75#L40)

### L79 ribetNormaliser

在有限支撑函数中取 $[\gamma a]-y[a]+p\sum_g\theta_g[g]$。对矩阵差 $u(g)-1$ 求值时，前两项给 $(u(\gamma a)-1)-y(u(a)-1)$，最后一项给 $p$ 倍的可调线性组合。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetCramer.lean&view=source&end=80#L77)
