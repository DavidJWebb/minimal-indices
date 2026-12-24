module

public import MinimalIndices.Main

/-!
# Proofs of the statements in Challenge

The original construction uses a particular universal oracle halting set K'.
The reductions below transfer its degree properties to each representative J.
-/

@[expose] public section
namespace MinimalIndices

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

-- The oracle above unfolds to LIS.oracle (χ K). Thus CEInK A and CEIn A K
-- are definitionally equal. Use completeness once in each direction.
private theorem jump_equiv {J : Set ℕ} (hJ : CompleteInK J) : K' ≡ᵗᵗ J :=
  ⟨tt_of_manyOne (hJ.2 K' (jump_ceIn K)),
   tt_of_manyOne (CEIn.manyOne_jump (A := J) (B := K) hJ.1)⟩

theorem fin_complete : CompleteInK FIN := by
  have hfin : CEIn FIN K := ceIn_K_iff_sigma02.mpr sigma02_FIN
  refine ⟨hfin, ?_⟩
  intro A hA
  exact ManyOneReducible.trans (q := (· ∈ K'))
    (CEIn.manyOne_jump (A := A) (B := K) hA) FIN_manyOneEquiv_K'.2

theorem meyer :
    ∃ φ : Numbering, Acceptable φ ∧
      ((¬ MIN φ ≤ᵗᵗ K) ∧ (¬ K ≤ᵗᵗ MIN φ)) ∧
      ∀ J : Set ℕ, CompleteInK J →
        MIN φ ≡ʷᵗᵗ J ∧
        (MIN φ ≤ᵗᵗ J ∧ ¬ J ≤ᵗᵗ MIN φ) ∧
        join (MIN φ) K ≡ᵗᵗ J := by
  obtain ⟨hinc, ⟨hle, hnot⟩, hjoin⟩ := corollary_3_9
  refine ⟨Construction.φ, Construction.φ_acceptable, hinc, ?_⟩
  intro J hJ
  have h := jump_equiv hJ
  have hw := Construction.φ_degrees.2
  exact ⟨⟨hw.1.trans h.1.wtt, h.2.wtt.trans hw.2⟩,
    ⟨hle.trans h.1, fun g => hnot (h.1.trans g)⟩,
    ⟨hjoin.1.trans h.1, h.2.trans hjoin.2⟩⟩

theorem kinber :
    ∃ ψ : Numbering, Acceptable ψ ∧
      ∀ J : Set ℕ, CompleteInK J → MIN ψ ≡ᵗᵗ J := by
  obtain ⟨ψ, hψ, hp⟩ := exists_acceptable_tt_complete
  refine ⟨ψ, hψ, ?_⟩
  intro J hJ
  have h := jump_equiv hJ
  exact ⟨hp.1.trans h.1, h.2.trans hp.2⟩

theorem distinct_degrees :
    ∃ ψ ξ : Numbering, Acceptable ψ ∧ Acceptable ξ ∧ ¬ (MIN ψ ≡ᵗᵗ MIN ξ) := by
  exact exists_two_tt_degrees

end Palomar
end MinimalIndices
