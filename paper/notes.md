# Reading the manuscript alongside Lean

The [paper](manuscript.pdf) preserves the text, formulas and layout of the nine numbered pages in black on white. An introductory page precedes page 1. The mathematical claims in Section 1 are the targets of the formalization. Lean checks declarations, so a successful build does not certify every sentence or bibliographic statement in the PDF.

## How to compare the statements

The independent [statement check](../verification/Manuscript.lean) starts from triples and the three coordinate moves, takes their symmetric closure, removes the origin and forms a matrix over the integers. It proves equality with the reduced matrix used by the formal project. It then checks the quotient, the order criterion for membership, the additive decomposition, exact exponent and the valuation for ordinary undirected spanning subgraphs that are trees.

Lean uses natural numbers for the multiplicities. Section 1 writes them in a compact form with subtraction. In particular, $s-3$ is negative for ordinary twists. The comparison proves the identities over the **integers**, including this sign.

$$
m_1=p^2+(s-3)p+1-2(s-1)^2,\qquad
m_2=2p-2-g+(s-1)^2,\qquad m_3=g.
$$

The graph isomorphism $t\mapsto 1-t$ uses $(x,y,z)\mapsto(y,x,xy-z)$. The statement that two groups for the same prime are isomorphic exactly when the twists have the same exceptional status is a separate claim about groups. It makes no assertion that all graphs in each class are isomorphic.

## Points of interpretation

- **Sections 2–3.** The signed group-algebra operator in the paper has the opposite sign to the positive graph Laplacian. Multiplication by $-1$ is an automorphism of the integer target lattice, so it does not change the cokernel. The character decomposition is used over a characteristic-zero field. Integral conclusions require additional arguments on the original lattice.
- **Section 4.** Logarithms in the expansion are truncated formal polynomials. For the normal-ordering argument, the relevant divisibility is by $p$. Before reducing fractions, coefficients of mixed or contracted terms have a factor $p!$ over a denominator prime to $p$. With scalar commutator, the denominators are of the form $2^k k!a!b!$ where $a+b+2k=p$ and $a,b<p$. This explains why those terms vanish in characteristic $p$. No divisibility of a reduced numerator by the whole factorial is needed.
- **The prime 19.** On the exceptional locus the next candidate in equation (6) is $19/13824$. Clearing the general expression by $41472$ gives the numerator 57 there. Vanishing at 19 identifies the need for another calculation. The exact depth six follows from a separate determinant certificate. The last row of Section 8 gives order 24, and $24-(19-1)=6$.
- **Sections 5–7.** The formal proof works with denominators cleared in integral pairings. It constructs the comparison data, proves mixed-term vanishing and obtains matching bounds on the central rank. The classification theorem has no input requesting a splitting, an eigenvalue estimate, a rank or a determinant valuation. At 5 the formal argument uses finite layer certificates for all twists.
- **Section 8.** [The example script](../scripts/examples.py) recalculates all eight transfer rows and their reflections. It also computes all three multiplicities for every twist at 5 and 7 by unit elimination on the reduced matrix modulo $p^4$. These examples are independent numerical cross-checks. The general result is a Lean proof.

## References

The manuscript cites [Mossinghoff and Pinner](https://arxiv.org/abs/2108.04870) for the Heisenberg determinant decomposition and [Holroyd and coauthors](https://arxiv.org/abs/0801.3306) for the matrix-tree connection. For the earlier appearance of the graph itself, see [Wang and Feng](https://arxiv.org/abs/1605.08123), proof of Theorem 1.1, published page 352. Their parameter is $k=-t$. The [literature review](../literature/review.pdf) gives the calculation and additional references.
