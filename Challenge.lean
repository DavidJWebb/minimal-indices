module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.RecursiveIn
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Set.BoolIndicator
public import Mathlib.Data.Set.Finite.Basic

/-!
# Meyer's minimal indices question

For a suitable acceptable numbering, the minimal indices compute the second
jump by a weak truth table, yet no truth table computes even the halting
set from them. One numbering witnesses all the degree claims in `meyer`.

Here the second jump is specified up to many-one degree. We quantify over
every set J many-one complete among the sets c.e. in K. This includes the
ordinary oracle halting set relative to K. The theorem `fin_complete` also
provides an explicit representative, so the quantifier is nonvacuous.
-/

@[expose] public section
namespace MinimalIndices

open Encodable Denumerable

/-- An indexed family of unary partial functions on the natural numbers. -/
abbrev Numbering := ℕ → ℕ →. ℕ

/-- An acceptable numbering is uniformly partial computable and admits a total
computable translation from every uniformly partial computable family. -/
def Acceptable (φ : Numbering) : Prop :=
  Partrec₂ φ ∧ ∀ ψ : Numbering, Partrec₂ ψ →
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e, φ (t e) = ψ e

/-- Indices with no smaller index for the same partial function. Equality
requires the same domain and agreement on that domain. -/
def MIN (φ : Numbering) : Set ℕ :=
  {e | ∀ j < e, φ j ≠ φ e}

/-- Decode a natural number as a program in Mathlib's enumeration. -/
def code (e : ℕ) : Nat.Partrec.Code := Denumerable.ofNat Nat.Partrec.Code e

/-- The reference numbering, fixed independently of the numbering under study. -/
def θ (e : ℕ) : ℕ →. ℕ := (code e).eval

/-- The domain of the reference program with index `e`. -/
def W (e : ℕ) : Set ℕ := (θ e).Dom

/-- The diagonal halting set for the reference numbering. -/
def K : Set ℕ := {e | (θ e e).Dom}

/-- Indices of reference programs with finite domain. -/
def FIN : Set ℕ := {e | (W e).Finite}

/-- The first `u` membership bits of the oracle, starting at position zero. -/
noncomputable def bits (B : Set ℕ) (u : ℕ) : List Bool :=
  (List.range u).map B.boolIndicator

/-- A truth-table reduction has computable use and a decoder that is total
computable on all inputs and answer strings. -/
def TTReducible (A B : Set ℕ) : Prop :=
  ∃ u : ℕ → ℕ, Computable u ∧
    ∃ d : ℕ → List Bool → Bool, Computable₂ d ∧
      ∀ x, d x (bits B (u x)) = A.boolIndicator x

/-- A weak truth-table reduction has computable use. Its partial computable
decoder must return the correct bit on the actual oracle prefix. -/
def WTTReducible (A B : Set ℕ) : Prop :=
  ∃ u : ℕ → ℕ, Computable u ∧
    ∃ d : ℕ → List Bool →. Bool, Partrec₂ d ∧
      ∀ x, A.boolIndicator x ∈ d x (bits B (u x))

scoped infix:50 " ≤ᵗᵗ " => TTReducible
scoped infix:50 " ≤ʷᵗᵗ " => WTTReducible

/-- Truth-table reducibility in both directions. -/
def TTEquiv (A B : Set ℕ) : Prop := A ≤ᵗᵗ B ∧ B ≤ᵗᵗ A

/-- Weak truth-table reducibility in both directions. -/
def WTTEquiv (A B : Set ℕ) : Prop := A ≤ʷᵗᵗ B ∧ B ≤ʷᵗᵗ A

scoped infix:50 " ≡ᵗᵗ " => TTEquiv
scoped infix:50 " ≡ʷᵗᵗ " => WTTEquiv

/-- The join places the bits of A at even positions and those of B at odd positions. -/
def join (A B : Set ℕ) : Set ℕ :=
  {n | if n % 2 = 0 then n / 2 ∈ A else n / 2 ∈ B}

namespace Palomar

/-- The total oracle giving 1 on K and 0 on its complement. -/
noncomputable def haltingOracle : ℕ →. ℕ :=
  fun x => Part.some (if K.boolIndicator x then 1 else 0)

/-- A is c.e. relative to K if it is the domain of a partial function
recursive in the characteristic function of K. -/
def CEInK (A : Set ℕ) : Prop :=
  ∃ f : ℕ →. ℕ, Nat.RecursiveIn {haltingOracle} f ∧ ∀ x, x ∈ A ↔ (f x).Dom

/-- J is c.e. in K, and every set c.e. in K many-one reduces to J. -/
def CompleteInK (J : Set ℕ) : Prop :=
  CEInK J ∧ ∀ A : Set ℕ, CEInK A → ManyOneReducible (· ∈ A) (· ∈ J)

/-- FIN represents the many-one degree of the second jump. -/
theorem fin_complete : CompleteInK FIN := by
  sorry

/-- Theorem 3.1 and Corollary 3.9. For a single acceptable numbering, its
minimal indices M are tt-incomparable with K, wtt-equivalent to the second
jump and strictly tt-below it. The join of M and K has the truth-table
degree of the second jump. -/
theorem meyer :
    ∃ φ : Numbering, Acceptable φ ∧
      ((¬ MIN φ ≤ᵗᵗ K) ∧ (¬ K ≤ᵗᵗ MIN φ)) ∧
      ∀ J : Set ℕ, CompleteInK J →
        MIN φ ≡ʷᵗᵗ J ∧
        (MIN φ ≤ᵗᵗ J ∧ ¬ J ≤ᵗᵗ MIN φ) ∧
        join (MIN φ) K ≡ᵗᵗ J := by
  sorry

/-- Kinber's positive example. For some acceptable numbering the minimal
indices have the truth-table degree of the second jump. -/
theorem kinber :
    ∃ ψ : Numbering, Acceptable ψ ∧
      ∀ J : Set ℕ, CompleteInK J → MIN ψ ≡ᵗᵗ J := by
  sorry

/-- The truth-table degree of the minimal indices depends on the acceptable
numbering. -/
theorem distinct_degrees :
    ∃ ψ ξ : Numbering, Acceptable ψ ∧ Acceptable ξ ∧ ¬ (MIN ψ ≡ᵗᵗ MIN ξ) := by
  sorry

end Palomar
end MinimalIndices
