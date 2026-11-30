# 相反 Harish–Chandra 参数的整数配对

### L14 exists_dual_pairing_of_isHCParam

设秩 $m>0$，两组权 $(\kappa,e)$ 与 $(\kappa',e')$ 的 Harish–Chandra 参数分别为 $l$ 和 $-l$。固定无限位，记 $\lambda_\kappa(j)=\sum_{j<h<m}\kappa(h)$。$l$ 的降序编号在取负后反转。比较两套参数公式

$$
2(e'+\lambda_{\kappa'}(j))+m-1-2j
=-\bigl(2(e+\lambda_\kappa(m-1-j))+m-1-2(m-1-j)\bigr)
$$

得到 $e'+\lambda_{\kappa'}(j)=-e-\lambda_\kappa(m-1-j)$。相邻两式相减给出 $\kappa'(h)=\kappa(m-h)$，取 $j=m-1$ 给出 $e'+e=-\sum_{0<h<m}\kappa(h)$。对每个位点应用这些等式，即可使用补子式对偶。[降序编号下的参数公式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l45-ishcparamexists_decrposition_eq) · [Lean 源码 · 对偶形状](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=24#L14)

令 $J:\Delta_\kappa\to\Delta_{\kappa'}$ 为整数对偶等距，取 $A=G_{\kappa'}J$。由两扭转指数的关系，$J\rho_{\kappa,e}(g)=\rho_{\kappa',e'}(g^{-\mathsf T})J$。Gram 转置关系给出 $\rho_{\kappa',e'}(g)^{\mathsf T} G_{\kappa'}\rho_{\kappa',e'}(g^{-\mathsf T})=G_{\kappa'}$，从而

$$
(\rho_{\kappa',e'}(g)u)^{\mathsf T}A\,\rho_{\kappa,e}(g)v=u^{\mathsf T}Av
$$

在任意特征零域成立。[整数对偶等距](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l102-exists_dual_isometry) · [Lean 源码 · 配对不变性](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=36#L32)

两套最高向量都是实的置换阵评价向量，并由 $J$ 相互对应。由标量自守形式的定义，$F_\eta(x,g)$ 是把 $\eta(g)$ 经无穷位逆元的共轭 Weyl 作用后，与 $-l$ 的最高向量作 Gram 配对。用 $Jv_l^+=v_{-l}^+$ 把后者写进 $A$，再由配对不变性把逆元作用移到另一项，得到 $F_\eta(x,g)=\eta(g)^{\mathsf T}A\,\rho_{\kappa,e}(\bar x)v_l^+$。[标量形式的定义](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l28-ofalgform) · [Lean 源码 · 自守形式的值](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=27#L25)

令 $K=J^{-1}$，$F_{\kappa'}$ 为整数 Fischer 配对矩阵。转置 $G_{\kappa'}F_{\kappa'}=H_{\kappa'}I$ 得 $F_{\kappa'}^{\mathsf T}G_{\kappa'}=H_{\kappa'}I$，因为 $G_{\kappa'}$ 对称。取整数矩阵 $C=KF_{\kappa'}^{\mathsf T}$，则 $CA=H_{\kappa'}I$。对复向量 $v$，令 $v'=\overline{Jv}$。由 $G_{\kappa'}$ 实对称，有 $u^{\mathsf T}Av=\langle v',u\rangle_{G_{\kappa'}}$。共轭保持 Gram 范数，$J$ 等距，因此 $\|v'\|_{\kappa'}^2=\|v\|_\kappa^2$。[Gram 与 Fischer 配对等式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l162-weylgram_mul_fockpairing) · [Lean 源码 · 左逆倍数](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=31#L28) · [Lean 源码 · 范数与配对](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=40#L37)

[Lean 源码](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=40#L14)
