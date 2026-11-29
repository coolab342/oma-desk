import Mathlib

/-!
# A120414: the conjectured Ramsey numbers R(n,n)

Source: https://oeis.org/A120414 (OEIS Foundation, CC BY-SA 4.0)
Credit: @coolab342

The original definition of the entry was: Conjectured Ramsey number R(n,n). It now names the
sequence by its formula a(0) = 0, a(1) = 1, and a(n) = ceiling((3/2)^(n-3) * n * (n-1)) for n >= 2.
The conjecture is that this closed form gives the diagonal two-colour Ramsey numbers.

Modelling choices:

* A simple graph on `Fin N` is an irreflexive symmetric relation `R : Fin N -> Fin N -> Prop`.
  That is the usual reading of a finite simple graph on `N` labelled vertices and it keeps the
  statement independent of any particular graph library.
* `HasRamsey n N` says that every such graph on `N` vertices has a clique of size `n` or an
  independent set of size `n`, that is, every red/blue colouring of the edges of the complete
  graph on `N` vertices has a monochromatic complete subgraph on `n` vertices.
* `R(n,n) = ramseyGuess n` is therefore stated as: the property holds at `ramseyGuess n` and fails
  at `ramseyGuess n - 1`. These two conditions are exactly the definition of the diagonal Ramsey
  number, and they avoid having to prove separately that a Ramsey number exists.
* The formula is evaluated in the reals, exactly as the exponent `(3/2)^(n-3)` is written in the
  entry, and then rounded up with `Nat.ceil`. For `n < 3` the truncated subtraction `n - 3` is
  `0`, so the statement is restricted to `n >= 3`, where the entry's formula applies verbatim.
-/

namespace OMA.S_oeis_a120414

/-- `HasRamsey n N`: every simple graph on `N` vertices, viewed as an irreflexive symmetric
relation on `Fin N`, has a clique or an independent set of `n` vertices. -/
def HasRamsey (n N : ℕ) : Prop :=
  ∀ R : Fin N → Fin N → Prop,
    (∀ i j, R i j → R j i) → (∀ i, ¬ R i i) →
      (∃ s : Finset (Fin N), s.card = n ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) ∨
      (∃ s : Finset (Fin N), s.card = n ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j)

/-- The closed form of the entry: `ceiling ((3/2)^(n-3) * n * (n-1))`. -/
noncomputable def ramseyGuess (n : ℕ) : ℕ :=
  Nat.ceil ((3 / 2 : ℝ) ^ (n - 3) * (n : ℝ) * ((n : ℝ) - 1))

/-- The conjecture recorded as the original definition of A120414: for `n >= 3` the number
`ceiling ((3/2)^(n-3) * n * (n-1))` is the diagonal Ramsey number `R(n,n)`, that is, it is the
least `N` such that every graph on `N` vertices has a clique or an independent set of size `n`. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    HasRamsey n (ramseyGuess n) ∧ ¬ HasRamsey n (ramseyGuess n - 1) := by
  sorry

end OMA.S_oeis_a120414
