module
public import MinimalIndices.Columns

/-! # Meyer's minimal indices question

The construction determines a single graph. We name its numbering so the
main theorem, the corollary and the comparison with a tt-complete example
can all refer to the same witness. -/

@[expose] public section
namespace MinimalIndices

namespace Construction

theorem exists_numbering : ∃ φ, Acceptable φ ∧ graph φ = G := by
  obtain ⟨_, ht⟩ := Schedule.leftward.stabilizes
  exact numbering ht

/-- The acceptable numbering with the graph enumerated in step 4.
Choice names the witness to the graph theorem. Its computability is part
of φ_acceptable, and the graph fixes every value uniquely. -/
noncomputable def φ : Numbering := exists_numbering.choose

theorem φ_acceptable : Acceptable φ := exists_numbering.choose_spec.1

theorem φ_graph : graph φ = G := exists_numbering.choose_spec.2

theorem φ_reserved (m : ℕ) : φ (endpoint (2*m+1) - 1) = θ m :=
  reserved φ_graph m

theorem φ_diagonal : CE (Action.D Schedule.before) ∧ ¬ Action.D Schedule.before ≤ᵗᵗ MIN φ := by
  obtain ⟨_, ht⟩ := Schedule.leftward.stabilizes
  obtain ⟨hd, hdiag⟩ := Schedule.diagonalization ht
  exact ⟨hd, hdiag _ (shape φ_graph ht)⟩

theorem φ_recovery : FIN ≤ʷᵗᵗ MIN φ := by
  obtain ⟨_, ht⟩ := Schedule.leftward.stabilizes
  exact wtt_of_oddCoding endpoint_pr.to_comp Schedule.history_pr.to_comp Schedule.leftward
    ht (shape φ_graph ht) (coding φ_graph ht)

/-- Theorem 3.1 for the specific numbering constructed above. -/
theorem φ_degrees : (¬ K ≤ᵗᵗ MIN φ) ∧ MIN φ ≡ʷᵗᵗ K' :=
  conclude_main φ_acceptable φ_diagonal.1 φ_diagonal.2 φ_recovery

end Construction

open Construction

/-- Theorem 3.1. No hypotheses on a schedule or on a realization remain. -/
theorem exists_acceptable_tt_incomplete :
    ∃ ψ : Numbering, Acceptable ψ ∧ (¬ K ≤ᵗᵗ MIN ψ) ∧ MIN ψ ≡ʷᵗᵗ K' :=
  ⟨φ, φ_acceptable, φ_degrees⟩

/-- Corollary 3.9 for the very same φ. -/
theorem corollary_3_9 :
    ((¬ MIN φ ≤ᵗᵗ K) ∧ (¬ K ≤ᵗᵗ MIN φ)) ∧
    (MIN φ ≤ᵗᵗ K' ∧ ¬ K' ≤ᵗᵗ MIN φ) ∧
    join (MIN φ) K ≡ᵗᵗ K' :=
  tt_consequences φ_degrees.1 φ_degrees.2.2 (tt_of_manyOne (MIN_manyOne_K' φ_acceptable.1))

/-- The minimal indices of acceptable numberings need not share a tt-degree. -/
theorem exists_two_tt_degrees :
    ∃ ψ ξ : Numbering, Acceptable ψ ∧ Acceptable ξ ∧ ¬ (MIN ψ ≡ᵗᵗ MIN ξ) := by
  obtain ⟨ψ, hψ, hne⟩ := exists_distinct_tt_degrees φ_acceptable φ_degrees.1
  exact ⟨ψ, φ, hψ, φ_acceptable, hne⟩

end MinimalIndices
