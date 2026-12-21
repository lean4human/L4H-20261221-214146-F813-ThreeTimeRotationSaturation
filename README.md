# Exact saturation by equal rotations of a maximally mixed qubit

## Original statement

For every real angle $\theta$, the maximally mixed initial qubit with equal y-axis rotations and final projective measurement satisfies A, B and D. Its violation is $\sin^2\theta/4$, its eight probabilities are $(1+S_1S_2\cos\theta)(1+S_2S_3\cos\theta)/8$, and its maximum is $(1+|\cos\theta|)^2/8$, equal to the stated sharp probability bound.

## Source or original work

Francesco Carli, Dario Melegari, Paolo Solinas, Three-Time Predictability and Quantum Random Number Generators, arXiv:2612.31219v1 (December 18, 2026). Page 12, Appendix A, subsection 5, Saturation by the model.

## Definitions and assumptions

A qubit initially has a real three-dimensional Bloch vector of norm at most one. Its first rotation is a real orthogonal three-by-three matrix of determinant one. The last measurement after the second rotation is described by a unit readout vector, a real bias and a nonnegative visibility with sum of absolute bias and visibility at most one. The first two measurements are ideal projective measurements in the z direction. All outcomes are binary, with Bool true representing the positive sign. The state is uncorrelated with other systems and induction is implemented by the sequential Born-rule probabilities.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix A. Proof and saturation of the three-time min-entropy bound

https://arxiv.org/pdf/2612.31219v1

Paper 6b298be0003f8976b915f552 / 5 / three-time-bound-appendix

SHA-256: 2f7be92622ad8f72ddd62ba5bd707d07142ae897d0eb6dd69e9c339e865243e0

Page 12, Appendix A, subsection 5, Saturation by the model

The model saturates the bound for every
