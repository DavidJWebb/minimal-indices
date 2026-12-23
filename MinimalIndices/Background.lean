module
public import MinimalIndices.Meyer
public import MinimalIndices.Positive
public import MinimalIndices.Coloring

/-! # Background for Meyer’s minimal indices question

This module imports the results on numberings, enumeration, the jump, reductions
and finite coloring. The final statements specify the hypotheses that the priority
construction must supply. -/

@[expose] public section
namespace MinimalIndices

variable {φ : Numbering} {A : Set ℕ}

/-! ## Classical results on minimal indices -/

/-- Schaefer, §8. Apply K'_tt_iff and the general upper bound on MIN. -/
theorem schaefer (hφ : Partrec₂ φ) :
    MIN φ ≡ᵗᵗ K' ↔ K ≤ᵗᵗ MIN φ ∧ K' ≤ʷᵗᵗ MIN φ := by
  exact ⟨fun h => K'_tt_iff.mp h.2,
    fun h => ⟨tt_of_manyOne (MIN_manyOne_K' hφ), K'_tt_iff.mpr h⟩⟩

/-- The existence result of Kinber, §6. Schaefer’s Theorem 2.17 gives
a stronger conclusion. This example is independent of the construction. -/
theorem exists_acceptable_tt_complete :
    ∃ ψ : Numbering, Acceptable ψ ∧ MIN ψ ≡ᵗᵗ K' := by
  exact ⟨Positive.numbering, Positive.acceptable,
    tt_of_manyOne (MIN_manyOne_K' Positive.acceptable.1),
    (tt_of_manyOne FIN_manyOneEquiv_K'.2).trans Positive.reduction⟩

/-! ## What remains once the construction has been verified -/

/-- Apply this to the φ and D constructed in §3. The existence of these
objects is the main task of the priority argument. -/
theorem conclude_main (hφ : Acceptable φ) {D : Set ℕ} (hD : CE D)
    (hdiag : ¬ D ≤ᵗᵗ MIN φ) (hread : FIN ≤ʷᵗᵗ MIN φ) :
    (¬ K ≤ᵗᵗ MIN φ) ∧ MIN φ ≡ʷᵗᵗ K' := by
  exact ⟨fun h => hdiag ((tt_of_manyOne (manyOne_K_of_ce hD)).trans h),
    (tt_of_manyOne (MIN_manyOne_K' hφ.1)).wtt,
    (tt_of_manyOne FIN_manyOneEquiv_K'.2).wtt.trans hread⟩

/-- Corollary 3.9 in a form independent of the particular numbering. -/
theorem tt_consequences (h : ¬ K ≤ᵗᵗ A) (hl : K' ≤ʷᵗᵗ A)
    (hu : A ≤ᵗᵗ K') :
    ((¬ A ≤ᵗᵗ K) ∧ (¬ K ≤ᵗᵗ A)) ∧
    (A ≤ᵗᵗ K' ∧ ¬ K' ≤ᵗᵗ A) ∧
    join A K ≡ᵗᵗ K' := by
  have hk : K ≤ᵗᵗ K' := tt_of_manyOne (manyOne_jump K)
  refine ⟨⟨fun g => jump_not_turingLe K (hl.trans g.wtt).turingLe, h⟩,
    ⟨hu, fun g => h (hk.trans g)⟩, join_tt_iff.mpr ⟨hu, hk⟩, hl.tt_join_K⟩

/-- Combining the constructed example with the positive one gives
the formulation of Meyer's question comparing two acceptable numberings. -/
theorem exists_distinct_tt_degrees (_hφ : Acceptable φ) (h : ¬ K ≤ᵗᵗ MIN φ) :
    ∃ ψ : Numbering, Acceptable ψ ∧ ¬ (MIN ψ ≡ᵗᵗ MIN φ) := by
  obtain ⟨ψ, hψ, he⟩ := exists_acceptable_tt_complete
  refine ⟨ψ, hψ, fun hEq => ?_⟩
  exact h ((K'_tt_iff.mp he.2).1.trans hEq.1)

end MinimalIndices
