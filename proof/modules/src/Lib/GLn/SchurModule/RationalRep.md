# Weyl 表示的行列式扭转

### L11 weylRep

对交换环 $R$ 及各位点的可逆矩阵 $g_\tau$，固定整数 $e_\tau$。权的 Weyl 作用定义为

$$
\rho_{\kappa,e}(g)=
\left(\prod_\tau\det(g_\tau)^{e_\tau}\right)S_\kappa(g).
$$

行列式是单位，因此负整数指数也有定义。等秩的 Schur 乘法公式给出 $S_\kappa(gh)=S_\kappa(g)S_\kappa(h)$。行列式扭转是乘法字符并与矩阵乘法交换，所以整个矩阵值映射保持单位与乘法。 [Lean 源码 · 将 Schur 作用乘以可逆行列式的整数幂](/?file=src%2FLib%2FGLn%2FSchurModule%2FRationalRep.lean&view=source&end=13#L9) · [Schur 的乘法公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l163-schur_mul_left)
