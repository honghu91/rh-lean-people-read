# 最低 K 型的投影与根锥消失

### L21 integral_conj_weightMinors_mul_dsCoeff

设 $x,b$ 属于符号酉群，$l=2\lambda$ 满足间隙条件，$\nu$ 对顺序 $-l$ 为 $K$ 优势权。记最低权为 $\Lambda=\lambda+\rho-2\rho_c$，并记 $\mu=\lambda+\rho$。假定 $\nu=\Lambda$，或 $\nu-\Lambda$ 不在根锥。选择整数顺序 $o$，使 $l_i>l_j$ 时 $o_i<o_j$，并取 $N=\langle o,\nu-\Lambda\rangle\ge0$。若 $\nu=\Lambda$，取 $o=-l$，有 $N=0$。否则由根锥的定义选 $o$ 使 $N>0$。因为 $l$ 的条目互异，顺序确定，$\nu$ 对 $o$ 仍优势，$-\mu$ 对 $-o$ 优势。 令 $m_w$ 为权主子式乘积，$c_\Lambda=\int_K|m_\Lambda(k)|^2\,dk$ 为归一化常数。 [系数积分的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen) · [根锥的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l233-hcparamrootcone) · [Lean 源码 · 选择检测根锥的整数顺序](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=31#L16)

以实解析曲线 $b(t)$ 从单位元连到 $b$。投影积分及所求右边作为 $t$ 的函数都实解析，左侧由系数的解析性和紧群上的解析族积分得到。故由恒等定理，只须在 $b(t)$ 充分接近单位元时证明等式。令 $a$ 为 $x$ 的符号块对角部分，$z=a^{-1}x$。对 $\psi_\lambda(xkb(t))$ 取块对角因子 $ak$，因为 $k^{-1}zk b(t)$ 对所有 $k\in K$ 一致保持严格增生。展开系数积分并重排两个紧群变量，得原投影等于 [从单位元出发的实解析曲线](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l68-exists_analytic_path)

$$
\frac1{c_\Lambda}\iint_{K^2}
m_\nu(kj^{-1})
\frac{m_\Lambda(aj)\overline{m_\Lambda(k)}}
{m_{-\mu}(j^{-1}zj\,k^{-1}b(t)k)}\,dj\,dk .
$$

这里用到了 $\overline{m_\nu(k)}=m_\nu(k^{-1})$ 及紧群 Haar 平移。 [积分与解析族](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l42-hcparamanalyticat_dscoeff) · [Lean 源码 · 归约到单位邻域并重排两个紧群变量](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=60#L32)

对第二个积分变量引入右平移 $k\mapsto k d(s)$，$d(s)=\operatorname{diag}(s^{o_i})$、$|s|=1$。紧群测度不变，可先对 $s$ 取圆周平均。对接近 $I$ 的 $S_k=k^{-1}b(t)k$，用顺序 $-o$ 的整因子分解

$$
d(s)^{-1} S_k d(s)=A_k(s)d(s)^{-1}B_kd(s),
\qquad A_k(0)=I .
$$

右侧的最后三角因子对权 $-\mu$ 的角色值仅依赖 $B_k$。$A_k(s)$ 可取在整个闭圆盘上充分接近 $I$，于是分母的剩余项始终严格增生，给圆盘上的解析因子。分子的 $\overline{m_\Lambda(kd(s))}$ 贡献 $s^{-\langle o,\Lambda\rangle}$。将其和 $m_\nu(kd(s)j^{-1})$ 配对，写成权 $\nu$ 的标准圆周平均，再乘剩下的 $s^{N}$。 [整因子分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l146-eventually_exists_torus_entire_factor) · [Lean 源码 · 提取圆周幂与三角字符](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=68#L53)

圆周平均取解析因子在零点的值。若 $N>0$，$s^N$ 使该值为零，故投影消失。若 $\nu=\Lambda$，则 $N=0$，平均引理给 $m_\Lambda(j^{-1})m_\Lambda(k)$，其余因子取 $A_k(0)=I$。这让双重积分分离成

$$
\frac1{c_\Lambda}
\left(\int_K\frac{m_\Lambda(aj)\overline{m_\Lambda(j)}}{m_{-\mu}(j^{-1}zj)}\,dj\right)
\left(\int_K\frac{|m_\Lambda(k)|^2}{m_{-\mu}(k^{-1}b(t)k)}\,dk\right).
$$

第一项积分为 $c_\Lambda\psi_\lambda(x)$，第二项为 $c_\Lambda\psi_\lambda(b(t))$，后一项使用分解的块对角部分取 $I$。于是得到 $c_\Lambda\psi_\lambda(x)\psi_\lambda(b(t))$。沿解析曲线从单位邻域延拓到 $t=1$，即证所求。 [权的圆周平均公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l167-isholofweightcircle_mean_weightminors) · [Lean 源码 · 圆周平均在零点只保留最低权](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=69#L45)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=69#L21)
