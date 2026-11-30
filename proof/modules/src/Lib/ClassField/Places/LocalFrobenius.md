# 局部赋值的规范化与 Frobenius

### L21 IsUniformiser.val_lt_one

在均匀元的定义中取 $x=\pi$。右侧的赋值弱不等式由自反性成立，故左侧给出 $\pi$ 的乘法赋值小于 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source#L21)

### L23 dvd_iff_valuationVia_le

在由 $A$ 限制到 $k$ 的赋值环中应用 `Valuation.Integers.dvd_iff_le`。具体来说，$y=xu$ 且 $u$ 整给出 $v(y)\le v(x)$。反过来，当 $x\ne0$ 时由不等式得 $v(y/x)\le1$，故商在整数环内。当 $x=0$ 时，该不等式强制 $y=0$，仍有整除。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=24#L23)

### L28 isUniformiser_iff_irreducible

均匀元的定义对 $x=\pi$ 给出 $v(\pi)<1$，所以 $\pi$ 位于赋值环。对环内元素 $x$，由 L23，$v(x)\le v(\pi)$ 等价于 $x\in(\pi)$，而 $v(x)<1$ 等价于 $x$ 在极大理想中。故均匀元的条件等价于 $(\pi)$ 为极大理想。离散赋值环中，这正是 $\pi$ 不可约的条件。对环外 $x$，$v(x)>1$，两个比较均为假，所以环内的等价足以恢复原定义。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=32#L28)

### L34 exists_val_eq_pow_index

代数元素 $x$ 的轨道有限，因为 Galois 作用的轨道映射局部常值而 $\Gamma$ 紧。取所有不同共轭的乘积。$\Gamma$ 置换各因子，故乘积固定，来自某个 $c\in k$。由假设，所有群元素保持 $A$，所以各因子的赋值均为 $A(x)$。因子个数是稳定子指数，于是 $v(c)=A(x)^{[\Gamma:\mathrm{Stab}(x)]}$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=39#L34)

### L42 IsUniformiser.card_quot

由 L28，$\pi$ 生成离散赋值环的极大理想 $\mathfrak m$。赋值相等说明 $x$ 与 $\pi^a$ 相互整除，所以 $(x)=(\pi^a)=\mathfrak m^a$。极大理想相邻幂的商各有 $q=\#(O/\mathfrak m)$ 个元素，逐层相乘得 $|O/(x)|=q^a$。当 $a=0$ 时商环只有一个元素，也满足公式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=45#L42)

### L47 IsUniformiser.exists_val_eq_zpow

由 L28，$\pi$ 在底域的离散赋值环中不可约。每个非零 $x\in k$ 能写成 $u\pi^a$，其中 $a\in\mathbb Z$，$u$ 是环中单位。因为 $v(u)=1$，所以 $v(x)=v(\pi)^a$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=50#L47)

### L54 IsUniformiser.val_pow_eq_iff_mul_ordRat

令 $v$ 为 $A$ 的乘法赋值，$\alpha=v(\pi)$，则 $0<\alpha<1$。对每个 $x\in\Omega^\times$，令 $m_x$ 为稳定子的指数。由 L34，$v(x)^{m_x}$ 是一个底域非零元素的赋值，再由 L47，可写成 $\alpha^{b_x}$，$b_x\in\mathbb Z$。定义 $f(x)=b_x/m_x$。由于 $m_x>0$ 且整数幂 $\alpha^j$ 互异，清分母可知 $f(xy)=f(x)+f(y)$。具体地，把 $v(xy)=v(x)v(y)$ 的两边升到 $m_xm_y m_{xy}$ 次方并比较 $\alpha$ 的指数，便得到这个加法公式。类似地，$v(x)^n=\alpha^a$ 与 $nb_x=m_x a$ 等价：正向升到 $m_x$ 次方，逆向用此正整数次幂在正值上的单射性。最后，所有均匀元的赋值相同，因为每个均匀元的赋值都小于 $1$，可两次代入对方的定义。故 $f$ 对任意均匀元满足 `ordRat` 的选取条件，所选的 `ordRat` 也满足该等价。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=64#L54)

### L66 IsUniformiser.ordRat_eq_one

将底域的 $\pi$ 视为 $\Omega^\times$ 中的元素。它的赋值就是限制赋值 $v(\pi)$。在 L54 取 $n=1,a=1$，由赋值等式得其规范化有理次数为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=68#L66)

### L72 IsLocalGalois.exists_isUniformiser

局部假设使 $A\cap k$ 为离散赋值环，取其中不可约元。它非零，因而在 $k^\times$ 中给出一个元素，并由 L28 满足均匀元的定义。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=73#L72)

### L75 IsLocalGalois.ordRat_eq_zero

由 L72 取均匀元，在 L54 取 $n=1,a=0$。因均匀元赋值的零次幂为 $1$，所需等价立即成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=76#L75)

### L81 IsLocalGalois.frobenius_spec

记 $B=A\cap\Omega$ 为上方赋值环，$O=B\cap K$，$R=B/\mathfrak m_B$，$r=O/\mathfrak m_O$，$q=|r|$。$\Gamma$ 保持 $B$，且在离散拓扑下连续作用，因为每个代数元素的稳定子开。由不动域性质，$B^\Gamma=O$。由 `Algebra.IsInvariant.isIntegral_of_profinite`，$B$ 整于 $O$，从而 $R$ 代数于 $r$。约化后，$g$ 是 $q$-Frobenius 恰当且仅当对每个 $\bar x\in R$ 有 $g\bar x=\bar x^q$，因为在 $B$ 中的两元素约化相等恰当且仅当其差的赋值小于 $1$。代数扩张 $R/r$ 上的 $q$ 次幂是自同构，应用 `stabilizerHom_surjective_of_profinite` 将它提升到 $\varphi\in\Gamma$。
+
+令 $C$ 为 $\varphi$ 的整数幂生成的闭子群。$B^C$ 的元素约化后由 $q$ 次幂固定，所以其约化在 $r$ 中。这是因为 $X^q-X$ 的 $q$ 个根已经全在 $r$ 中。因此任意 $g\in\Gamma$ 在 $R$ 上的作用固定 $B^C$ 的约化。再次应用同一个提升引理，这次对 $C$ 及其不变环，取 $s\in C$ 与 $g$ 在 $R$ 上作用相同。于是 $s^{-1}g$ 在惯性群中。紧群中非负幂的闭包已等于 $C$，故可用 $\varphi^n$ 逼近 $s$。右乘固定惯性元素 $s^{-1}g$ 后，得到 $\varphi^ni$ 的稠密性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=105#L81)
