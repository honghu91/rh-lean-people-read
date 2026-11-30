# Katz 导数估值的可达性

### L15 CMLattice.katz_divisibility_limit

固定 $p$ 进嵌入和次数 $n$。记 $A_k$ 为 $\phi$ 的整级数中 $k$ 阶导数在原点的最大 $p$ 进模。最大值可取到，因为这些级数由平移后的 $\wp'$ 的幂生成，而一个固定次数只涉及有限个非零贡献。把取最大值的一个级数代入 $X+Y$，曲线加法公式使它属于两变量的整 $\phi$ 级数环。比较 $X^iY^j$ 的系数并乘 $i!j!$，二项式因子恰给 $(i+j)!$，而两变量的最大模由两份一变量最大模相乘控制。因此 $A_{i+j}\le A_iA_j$。[Lean 源码 · 选最大单项式及加法公式](/?file=src%2FNew%2FCurve%2FKatzDivisibility.lean&view=source&end=29#L12)

令 $c_k=A_k/p^{(\rho_p-1/(p-1))k}$。这个归一化保持 $c_{i+j}\le c_i c_j$。若所求次数 $n$ 上没有达到下界的级数，则 $c_n<1$；$n=0$ 时常数 $1$ 已达到。对 $k=rn+s$、$0\le s<n$，归纳给 $c_k\le c_n^r c_s$，故 $c_k\to0$。

现在取形式参数定理给出的 $T,\varpi,S$，满足 $T(\varpi X)=\varpi S(X)$、$|\varpi|=p^{-\rho_p}$，并且 $S-S^{p^e}\equiv X$ 模某个严格小于一的元素。$T$ 是整 $\phi$ 级数，故 $|k!\,T_k|\le A_k$。由 $|k!|_p\ge p^{-k/(p-1)}$，有

$$
|S_k|=|\varpi|^{k-1}|T_k|\le |\varpi|^{-1}c_k .
$$

因此高次系数模严格小于一，$S$ 在剩余域的像是一个多项式。它满足 $\bar S-\bar S^{p^e}=X$。若 $\bar S$ 为常数，左边也是常数；若非常数，左边的次数为 $p^e\deg\bar S>1$，仍不可能。故反设不成立，某个整 $\phi$ 级数的 $n$ 阶导数的模至少为 $p^{(\rho_p-1/(p-1))n}$。[形式参数的构造](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l132-cmlatticeexists_formal_parameter) · [Lean 源码 · 由几何衰减截断并作次数反证](/?file=src%2FNew%2FCurve%2FKatzDivisibility.lean&view=source&end=42#L30)

[Lean 源码](/?file=src%2FNew%2FCurve%2FKatzDivisibility.lean&view=source&end=42#L15)
