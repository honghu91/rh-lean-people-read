# 把 theta 积分之差写成等变线性映射

### L17 thetaSmall

在较小一侧，从列数据 $\Psi$ 取转置，使它成为用于 $W,V$ 的行数据。在原分裂位点的共轭位点读取有限部分，再与无穷位向量 $v$ 组成 theta datum。两端角色为 $\mathrm{rankTwist}(\nu,n)$ 和 $\upsilon^{\operatorname{rk}V}$，沿 $U(V)$ 的商积分就是 $\theta_{\mathrm{small}}(v,\Psi)$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=18#L14)

### L26 exists_isEquivariantLift

设源 $W$ 偶秩，$v,v'$ 是两组快速衰减数据，$c$ 为固定复数。固定参数 $\sigma$，以两个目标空间的指标分拆源空间的指标。两个 theta 商积分在有界数据上各由一个线性映射计算。第一条路线沿行数据 $\Phi$ 取值。目标端换元给出它对 $\Phi(g\,\cdot)$ 的行列式等变性，因此可应用局部配对的线性因子引理。于是存在一个线性映射，只用列数据 $\Psi$ 即可恢复相配的 $\Phi$ 对应的第一积分。减去 $c$ 倍的第二个线性 theta 积分，得到 $\mathcal D$。以所有局部相配对在第二个坐标的像为 $M$。若一对数据满足整配对条件且 $\Psi$ 局部常值，则 $\Psi$ 属于 $M$，并有

$$
\mathcal D\Psi=\theta_{\mathrm{large}}(v,\Phi)
-c\,\theta_{\mathrm{small}}(v',\Psi).
$$

[线性 theta 积分](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean#l56-exists_linear_thetaintegral) · [相配行数据的线性因子](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l70-matchingpairsexists_linear_factor) · [Lean 源码 · 构造 $M$ 和 $\mathcal D$](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=42#L23)

每个 $\mathcal D\Psi$ 是两个自守函数的线性组合。对分裂支撑内的有限平移，把相配行、列数据按局部群同时平移，故新的列数据还在 $M$。将平移移到 Weil 数据上，在原支撑和共轭支撑分别读取行列式角色。偶秩使秩扭转角色的分解相容，两项的剩余乘子都是 $\mathrm{localChar}(\upsilon^{b})^{-1}$ 在局部行列式上的值，其中 $b=\operatorname{rk}V'$。因此 $\mathcal D$ 保持该等变律。在支撑外，整有限平移固定两边的有限数据，所以也固定差。最后，证明第一积分因子所需的等变性时，可将局部平移选为有限群元的读数；在目标商按该群元换元，再用 Weil 的数据变换公式，得到所需的行列式因子。[相配对在平移下稳定](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l46-matchingpairstranslate_mem) · [Lean 源码 · 支撑内外的等变律与换元](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=60#L42)

[等变提升的条件](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLineParabolic.lean#l150-isequivariantlift) · [Lean 源码](/?file=src%2FNew%2FExchange%2FExchangeDifference.lean&view=source&end=60#L26)
