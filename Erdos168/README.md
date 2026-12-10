# Lean 4 proof companion

This directory formalizes the **conditional proof core** of [the dyadic-ray note](../note.md) (Chucheng Yang). It does not claim an end-to-end Lean proof for every real ray or a proof of irrationality of the extremal density in Erdős Problem 168.

The main declaration is [`Erdos168.dyadic_ray_irrationality`](DyadicRay.lean). It assumes a colour-count recurrence, bounds on the scaled deviation and averages of the remainder sizes, and forced zero phases along each arithmetic progression. It proves infinitely many ones, failure of eventual periodicity, and exclusion of a rational binary value in an integer-remainder formulation. The exact frequency $1/3$ and the verification of those hypotheses for the actual real-parameter lattice trajectories are in the written note, not this Lean declaration.

## Reproduce

With Lean **4.36.0** on PATH, run from the repository root in a POSIX shell. These files use Lean’s bundled library, not Mathlib.

```sh
export LEAN_PATH=.
for module in BMCBridge MarginalIrrationality BinaryOrbit SignedExchange AxisSeparation ColourScaling DyadicRay; do
  lean -o "Erdos168/$module.olean" "Erdos168/$module.lean" || exit 1
done
printf '%s\n' 'import Erdos168.DyadicRay' '#print axioms Erdos168.dyadic_ray_irrationality' | lean --stdin
```

The checked axiom list for the cited declaration is `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or custom axioms. The other source files are transitive dependencies of the dyadic-ray proof.
