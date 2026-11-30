# 好素位上的 Theta 环面约化

### L23 ThetaTorus.hasGoodReduction_and_val_card_eq_one

设 $\mathfrak p$ 为沿 $\rho$ 拉回的极大理想，$n=|D.T|$。好素位条件给 $r,n\notin\mathfrak p$，故 $v(r)=v(n)=1$。它还给素数 $p$、整数 $b$ 和另一素位 $\mathfrak w\ne\mathfrak p$，使两理想都含 $p,\beta-b$，且 $\beta-b$ 与 $\bar\beta-b$ 互素。于是 $v(p)<1$、$p\nmid n$、$v(\Phi_{v_0}(\bar\beta-b))=1$。另选 $t\in\mathfrak w\setminus\mathfrak p$，则 $v(\Phi_{v_0}(t))=1$。

将原形式与其沿乘 $i$ 的拉回取平均，取 $H=(B+B(i\,\cdot,i\,\cdot))/2$。由原形式的对称关系，$H$ 与 $B$ 有相同的 Riemann 形式。它具有正性，格受整数环作用保持，该作用的共轭是伴随，且 $\beta+\bar\beta=1$，所以满足 `hasMultiplicativeNorm_of_expanding` 的 Hermitian 作用条件。对偶格模周期格受 $n$ 杀掉，由 `dualLattice_periodLattice` 及挠子群阶数的消去性质可见。$H$ 的对偶格同样满足这一点。

为验证膨胀条件，给任意正半径，由 `exists_pow_eq_span_inv_lt` 取 $\mathfrak w^k=(a)$，其中 $a$ 非单位，且所有复嵌入下 $a$ 的逆任意小。令 $c=\bar a$。因为 $p,\beta-b\in\mathfrak w$，$a$ 整除相应的 $k$ 次幂，故 $c\mid p^k$，且 $c$ 与 $a$ 互素，因为 $\beta-b$ 和 $\bar\beta-b$ 互素。$c$ 的复线性乘法之逆由各共轭 CM 嵌入的倒数组成，沿连续的复乘表示趋近于零。

最后验证 $v(\det F(\bar c))=1$，其中 $F$ 为整数环作用。若 $y\in\mathfrak w$ 且某个复嵌入下 $v(\sigma(y))=1$，从 $a\mid y^k$ 和代数整数的像赋值至多 $1$，得 $v(\sigma(a))=1$。在 $\Phi_{v_0}$ 用 $t$。在 $\overline{\Phi_{v_0}}$ 用 $\beta-b$ 与上面的互素性。在其余所选 CM 嵌入也用 $\beta-b$，因为 `D.emb_beta_eq_of_ne` 将该嵌入处的 $\beta$ 像与上述共轭像匹配。标准坐标下 $F(a)$ 的行列式是这些嵌入值的幂的乘积，因而赋值为 $1$。此时可用膨胀引理，得挠点的上确界范数可乘。与原有的极化条件、$r>1$、对偶格条件和 $v(r)=1$ 合并，得到好约化，并已有 $v(n)=1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FArcReduction.lean&view=source&end=53#L23)
