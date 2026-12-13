# A single transition between types of isoperimetric sets in the plane with ball density - Lean Verification

In [*Some isoperimetric problems in planes with density*](https://doi.org/10.1007/s12220-009-9109-4) (*J. Geom. Anal.* **20**, 243–290, 2010), A. Cañete, M. Miranda Jr. and D. Vittone studied which shapes minimize weighted perimeter for a given weighted area.

**Problem.** The density is $0 < \lambda < 1$ on the closed unit disk and $1$ outside. Above weighted area $\lambda\pi$, two shapes compete: a two-arc region containing the unit disk (B) and a disk meeting the unit circle orthogonally (C). [Question 2](https://arxiv.org/abs/0906.1256v1) asks: once C minimizes, can B ever minimize again at a larger area?

**Solution.** [Rosa Pavlak and Xi Sisi Shen](https://arxiv.org/abs/2612.12335) proved there is exactly one transition: B minimizes before it, both types tie at it, and C alone minimizes afterward.

The [Lean 4 proofs](Lean/) establish the scalar comparison unconditionally. The geometric classification assumes the stated geometric laws and the original paper’s results on existence and candidate shapes. [Lemma guide (PDF)](Lemma-Guide.pdf)
