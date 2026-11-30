# 从平行四边形律构造 theta 齐次坐标

### L26 Uniformisation.appell_humbert

设 $e:V\to A(\mathbb C)$ 为一致化映射，核为格 $L$。设 $N$ 给出射影嵌入，且其 Picard 类满足平行四边形律。记 $p_1,p_2$ 为两投影。由平行四边形律，$(p_1^*N\otimes p_2^*N)^2\otimes((p_1+p_2)^*N\otimes(p_1-p_2)^*N)^{-1}$ 的 Picard 类平凡，由 picClass_eq_iff 有无零点的标架。为各点选 $N$ 的坐标图。记 $C(e x,e y)$ 为上述标架在由 $x,y,x+y,x-y$ 的图所定的坐标，记 $\Phi_z(w)$ 为从 $e(w)$ 的所选图转到 $e(z)$ 的所选图的过渡标量在 $e(w)$ 的值。$\Phi_z(z)=1$ 且在 $z$ 附近非零。固定图下射影坐标的比是全纯的，而标架的坐标变换式给出
$\displaystyle \frac{C(e x,e y)}{C(0,0)}\frac{\Phi_{a-b}(x-y)\Phi_{a+b}(x+y)}{(\Phi_a(x)\Phi_b(y))^2}$
在 $(a,b)$ 处解析。

沿对角在原点附近对该式取解析对数，写其齐次展开为 $\sum P_n$。加倍方程的对数形式在次数 $n$ 的系数为 $(2^n-4)G_n$。对 $n\ne2$ 取 $G_n=P_n/(2^n-4)$，在次数 $2$ 取零，并用双线性式 $q$ 的对角值抵消 $P_2$。系数放大倍数至多为一，故 $G$ 在足够小的球内收敛。于是局部取 $\sigma(z)=\exp(\sum G_n(z))/\Phi_0(z)$，满足
$\displaystyle \sigma(2z)=\sigma(z)^4\exp(q(z,z))\,C(e z,e z)/C(0,0)$。
按 $\lfloor\|z\|/r\rfloor$ 递归从 $z/2$ 将 $\sigma$ 延拓到球外。减半严格降低这个量，局部方程与递归方程在球内相容，所以等式全局成立。再按同一递归，利用固定图下的解析式及非零分母，证明 $\sigma$ 处处非零，且 $\sigma(w)\Phi_z(w)$ 在每个 $z$ 附近解析。

置
$\displaystyle W(x,y)=\frac{(\sigma(x)\sigma(y))^2 C(e x,e y)}{\sigma(x-y)\sigma(x+y)C(0,0)}$。
上述固定图下的解析表达消去过渡标量，故 $W$ 是处处非零的整函数。加倍式和 $q$ 的平行四边形恒等式使 $W(2x,2y)/W(x,y)^4$ 仅依赖 $e(x),e(y)$，故固定 $x$ 后对 $L$ 周期。应用平凡数据 $(0,1)$ 的 IsAppellHumbert.eq_exp_of_ne_zero，此商关于 $y$ 为常数。对第二变量求导并约去非零因子，得对数导数 $P=(\partial_2 W)/W$ 满足 $P(2x,2y)=2P(x,y)$。由在原点可微时的加倍引理，$P$ 为复线性。 [由加倍等式推出线性](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l80-eq_fderiv_of_double)

对 $l\in L$ 置 $g(z)=\sigma(l+z)/\sigma(z)$。由于 $e(l+z)=e(z)$，过渡因子在商中消去，$g$ 在原点解析。$W$ 的公式给出
$\displaystyle g(x+y)g(x-y)W(l+x,y)=g(x)^2W(x,y)$。
在 $y=x$ 对此式的第二变量求导，得 $g$ 在 $2x$ 的对数导数为 $g'(0)/g(0)+P(x,x)-P(l+x,x)=g'(0)/g(0)-P(l,0)$，与 $x$ 无关。由自守因子引理得形式 $B$，它对第一变量实线性、对第二变量复线性，且实部对称。位移公式为 $\sigma(z+l)=\sigma(z)\exp(B(l,z))\sigma(l)/\sigma(0)$。 [由常数对数导数得到自守因子](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l28-exists_factor_of_automorphy)

取 $\chi(l)=\sigma(l)/(\sigma(0)\exp(B(l,l)/2))$。在 $l\in L$ 时，加倍公式中的 $C$ 因子为一。分别在 $0,l,2l$ 比较位移和加倍公式，消去 $\exp(q(l,l))$，得到 $\chi(l)^4=1$，故 $\lvert\chi(l)\rvert=1$。对两个格向量展开位移公式和 $B(l+m,l+m)$，由 $B$ 的实部对称，剩下的指数是 Riemann 形式给出的交叉项，得到 IsAppellHumbert 的半特征乘法公式 $\chi(l+m)=\chi(l)\chi(m)\exp(\pi i E(m,l))$。将 $N$ 的齐次坐标乘 $\sigma$，得处处全纯的 $\theta_i$。同一位移公式给出 theta 变换律，$\sigma$ 非零保证其仍是 $e(z)$ 的齐次坐标。

若 Riemann 形式在非零 $v$ 上的正性条件不成立，由 IsAppellHumbert.apply_smul_of_nonpos，整条复直线 $tv$ 上的坐标与原点坐标只差同一非零指数因子。射影嵌入分离点，故 $e(tv)=e(0)$ 对所有 $t$ 成立。由一致化的 linear_ext，这迫使 $v=0$，矛盾。因此所得 Riemann 形式正。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FAppellHumbert.lean&view=source&end=106#L26)
