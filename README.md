# Irrationality along dyadic rays for a three-colour minimum observable

**Author: Chucheng Yang**

This research note defines an auxiliary binary observable $\varepsilon$ from a corrected three-colour count on the lattice points $2^u3^v\le x$. For **every real $t\ge1$**, the bits $a_j=\varepsilon(2^j t)$ have limiting frequency of ones $1/3$ and are not eventually periodic; consequently,
$$
U(t)=\sum_{j\ge1}a_j2^{-j}
$$
is irrational.

**This note does not prove irrationality of the extremal density in Erdős Problem 168.** The observable $\varepsilon$ is not a $0/1$ increment of the original finite optimum, and irrationality of $U(t)$ on every ray does not imply irrationality of its weighted integral.

The proof in one sentence: positive frequency gives infinitely many ones, while every arithmetic residue class repeatedly meets a phase that forces a zero, ruling out any eventual period.

## Read the proof

[Read the self-contained note](note.md). It includes the definitions, the elementary irrational-rotation estimate, all indexing and endpoint details, and the separate connection to the original density. The ray theorem does not use the exact finite-cover theorem of Li, Li, and Yang.

## Finite illustration

With Python 3, run from this directory:

```bash
python examples/verify_prefix.py
```

Expected output:

```text
t=1 010010100001000110001001
t=3 100011000100101000100001
t=7 010100101000010001100010
ties and h=0: OK
correction boundaries: OK
48 doubling recurrences: OK
finite illustration, not a proof
```

The script uses only the standard library, with integers and `Fraction` for exact comparisons. It illustrates short prefixes and special cases; it is **not a proof** of the infinite theorem.

## Background and references

- [Erdős Problems #168](https://www.erdosproblems.com/168): the original extremal-density problem and its irrationality question.
- Jianbo Li, Shisheng Li, and Xicheng Yang, [*An exact formula for the density of sets without $\{n,2n,3n\}$*](https://arxiv.org/abs/2612.11149): background for the corrected colour count and the external finite-cover formula discussed in the note's connection section. The ray theorem and the dyadic-shell identity here are independent of that formula.
- The needed frequency fact for irrational rotations and the eventual-periodicity fact for rational binary expansions are proved in the [note](note.md#proof), rather than cited without proof.

## Status

This is a research note for discussion. It has not been externally peer-reviewed, no comprehensive priority search has been completed, and no formal verification of this note is claimed.
