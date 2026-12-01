# An integral pairing for opposite Harish–Chandra parameters

### L14 exists_dual_pairing_of_isHCParam

Let the rank be $m>0$ and suppose the weights $(\kappa,e)$ and $(\kappa',e')$ have Harish–Chandra parameters $l$ and $-l$, respectively. At a fixed infinite place write $\lambda_\kappa(j)=\sum_{j<h<m}\kappa(h)$. Negation reverses the descending order of the coordinates of $l$. Comparing the parameter formulas gives

$$
2(e'+\lambda_{\kappa'}(j))+m-1-2j
=-\bigl(2(e+\lambda_\kappa(m-1-j))+m-1-2(m-1-j)\bigr)
$$

It follows that $e'+\lambda_{\kappa'}(j)=-e-\lambda_\kappa(m-1-j)$. Taking differences at adjacent indices gives $\kappa'(h)=\kappa(m-h)$, and taking $j=m-1$ gives $e'+e=-\sum_{0<h<m}\kappa(h)$. Apply these identities at every place to use the duality by complementary minors. [Parameter formula in decreasing order](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l45-ishcparamexists_decrposition_eq) · [Lean source · Dual weight shape](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=24#L14)

Let $J:\Delta_\kappa\to\Delta_{\kappa'}$ be the integral dual isometry and put $A=G_{\kappa'}J$. The relation between the two twist exponents gives $J\rho_{\kappa,e}(g)=\rho_{\kappa',e'}(g^{-\mathsf T})J$. The Gram transpose identity gives $\rho_{\kappa',e'}(g)^{\mathsf T} G_{\kappa'}\rho_{\kappa',e'}(g^{-\mathsf T})=G_{\kappa'}$. Hence

$$
(\rho_{\kappa',e'}(g)u)^{\mathsf T}A\,\rho_{\kappa,e}(g)v=u^{\mathsf T}Av
$$

over every field of characteristic zero. [Integral dual isometry](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l102-exists_dual_isometry) · [Lean source · Invariance of the pairing](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=36#L32)

The two highest vectors have real coordinates given by evaluation on permutation matrices, and $J$ carries one to the other. By the definition of the scalar automorphic form, $F_\eta(x,g)$ is the Gram pairing of the highest vector for $-l$ with the result of applying the conjugate Weyl action at the inverse infinite component to $\eta(g)$. Use $Jv_l^+=v_{-l}^+$ to bring the highest vector into the pairing with $A$, and use invariance to move the inverse action to the other argument. This gives $F_\eta(x,g)=\eta(g)^{\mathsf T}A\,\rho_{\kappa,e}(\bar x)v_l^+$. [Definition of the scalar form](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l28-ofalgform) · [Lean source · The value of the automorphic form](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=27#L25)

Let $K=J^{-1}$ and let $F_{\kappa'}$ be the integral Fischer matrix. Transpose $G_{\kappa'}F_{\kappa'}=H_{\kappa'}I$ and use symmetry of $G_{\kappa'}$ to obtain $F_{\kappa'}^{\mathsf T}G_{\kappa'}=H_{\kappa'}I$. Thus the integral matrix $C=KF_{\kappa'}^{\mathsf T}$ satisfies $CA=H_{\kappa'}I$. For a complex vector $v$ put $v'=\overline{Jv}$. Since $G_{\kappa'}$ is real and symmetric, $u^{\mathsf T}Av=\langle v',u\rangle_{G_{\kappa'}}$. Conjugation preserves the Gram norm and $J$ is an isometry. Therefore $\|v'\|_{\kappa'}^2=\|v\|_\kappa^2$. [Gram–Fischer matrix identity](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l162-weylgram_mul_fockpairing) · [Lean source · Integral left inverse up to a scalar](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=31#L28) · [Lean source · Norm and pairing](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=40#L37)

[Lean source](/?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean&view=source&end=40#L14)
