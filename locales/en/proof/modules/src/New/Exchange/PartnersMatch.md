# From integral matrix partners to matching local sections

### L14 IsPartner.mem_matchingPairs

Assume $\chi$ is tame, $(\Phi,\Psi)$ satisfies the partner identity on the integral general linear group, and $\Psi$ is locally constant. Both sides are supported on primitive matrix blocks. The set of primitive columns is the continuous image of the integral group and is compact, and the primitive sets are clopen. On the integral group write $\Phi(x_k)$ as $k\mapsto\chi(\det k)\Psi(y_k)$. The right-hand side is locally constant there and depends only on $x_k$. For any fixed value, the preimage of its complement is closed in the compact integral group. Its image along $k\mapsto x_k$ is closed as well. Thus $\Phi$ is locally constant on the primitive row blocks. Extending by zero gives locally constant, compactly supported data on both sides. [The primitive matrices form a clopen set](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l60-tamelocalcharisclopen_primitive) · [Lean source · Descend local constancy from the integral group](/?file=src%2FNew%2FExchange%2FPartnersMatch.lean&view=source&end=19#L14)

For any invertible completion $k$, only the unique coset making each block primitive contributes to the respective local section. Choose the corresponding basis changes $g,u$ so that $x_k^{\mathsf T}g$ and $y_k u$ are primitive. Set $j=k\operatorname{diag}(u,(g^{\mathsf T})^{-1})$. Then $x_j=g^{\mathsf T}x_k$ and $y_j=y_k u$. First use primitivity of $x_j$ to choose an integral completion. Its leading columns and $y_j$ are primitive integral bases of the same kernel. Their change-of-basis matrix and its inverse can be computed using their integral left inverses, so the change lies in the integral general linear group. Thus $(x_j,y_j)$ admits an integral completion. Its determinant equals $\det j$, because two completions with both blocks fixed differ by a triangular block matrix with identity diagonal blocks.

Apply the original partner identity to that integral completion and substitute $\det j=\det k\det u/\det g$ to obtain

$$
\chi(\det g)\Phi(x_j)=\chi(\det k)\chi(\det u)\Psi(y_j).
$$

The sides are the local sections at the primitive row and column representatives with the required character factors. This gives $\breve\Phi(x_k)=\chi(\det k)\breve\Psi(y_k)$ and proves that the local sections match. [Single contributing term for a primitive local section](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l55-localsection_of_primitive) · [Lean source · Complete the two blocks together and compare determinants](/?file=src%2FNew%2FExchange%2FPartnersMatch.lean&view=source&end=26#L19)

[Lean source](/?file=src%2FNew%2FExchange%2FPartnersMatch.lean&view=source&end=26#L14)
