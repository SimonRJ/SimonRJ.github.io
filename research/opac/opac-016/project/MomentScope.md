# Part XVI · Moment bounds in Lean

The moment files formalise Section 7 of `Moments.tex` and the link to the error table in Section 5 of `Core.tex`. They work over a linearly ordered field. All moment calculations use finite sums or the algebraic formula for an interval average.

| Lean file | Main result |
| --- | --- |
| `MomentBase.lean` | `RawMoments.product_moment` derives the binomial formula from a finite product of weighted sample sets. `Standard` and `Jittered` specify the intervals in the two columns of the moment table. |
| `MomentWeights.lean` | `RawMoments.shares` bounds the relevant monomials for nonnegative relative standard deviations whose squares sum to one. |
| `MomentClosure.lean` | `RawMoments.Standard.combine` proves all nine bounds for the binomial sum. `Standard.product` applies the result to independent finite variables. |
| `MomentJitter.lean` | `RawMoments.Standard.smooth` gives the post-jitter bounds at half-width $1/(2σ)$ whenever $σ≥38$. This retains the original discrete scale. |
| `MomentCells.lean` | `RawMoments.cellErrors` proves the rounded errors for the finite average of `TailDrop.intervalMoment` on the individual cells. The polynomial identity for each cell is checked through degree eight. |
| `MomentRows.lean` | `RawMoments.Row.Good.mul` treats a convolution in the original nonnegative integer degrees. `Good.all` and `Row.allCellErrors` handle a nonempty list of rows. `Row.paddedProduct` gives the standardised moment hypothesis on a full range of degrees after zero extension. The centre and squared scale equal the mean and variance by `Good.mean` and `Good.variance`. |
| `MomentTail.lean` | `TailData.smoothErrors` converts the centred cell formula to consecutive grid boundaries and proves the exact error predicate used by the 56 certificate records. |

For the product induction each input row must be normalised and satisfy the single-row bounds, including the lower bound on its scale. The function supplied to `Row.Quadrature` must return a nonnegative square root of the sum of two squared scales in the stated range. The binary result accepts the relevant square root directly. `Row.mult` computes the new weights by summing over every pair of input indices with the given degree sum.

The single-row estimates in Sections 1–6 of `Moments.tex`, including the polynomial sign tests, are separate inputs. These modules do not derive them from the cycle counts. They supply the moment input to the tail comparison. They do not establish the midpoint inequality or verify the pointwise polynomial certificate.

Compile in table order with Lean 4.19.0. Build `TailDrop` before `MomentBase` and `CellMixture` before `MomentTail`, together with their dependencies.
