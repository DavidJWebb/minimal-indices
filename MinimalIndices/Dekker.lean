import MinimalIndices.Reductions
import Pi01Tour.Representatives

/-! # Dekker sets and the interface with A Tour of Π⁰₁-Immunity

We use the positive half of Corollary 4.6 and the preservation theorem
of Corollary 4.9. The Tour's prefix codes and persistent strings are used
throughout, so no recoding of strings or comparison of moduli is needed. -/

namespace MinimalIndices

open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.Computability
open scoped Computability

/-- An infinite set with no infinite co-c.e. subset. -/
def Pi01Immune (A : Set ℕ) : Prop :=
  A.Infinite ∧ ∀ B : Set ℕ, CE Bᶜ → B ⊆ A → B.Finite

/-- For subsets of ℕ the Tour's empty-oracle definition agrees with
the formulation in terms of c.e. complements used here. -/
theorem pi01Immune_iff_tour {X : Set ℕ} : Pi01Immune X ↔ Pi01Tour.Pi01Immune X := by
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨hi, fun B hp hb hs => hb (h B (isPi_one_empty_mem_iff_rePred_notMem.mp hp) hs)⟩
  · intro h
    refine ⟨h.1, fun B hc hs => ?_⟩
    by_contra hi
    exact h.2 B (isPi_one_empty_mem_iff_rePred_notMem.mpr hc) hi hs

/-- The bits used by our tt and wtt decoders are exactly the strings
which the Tour encodes as natural numbers. -/
theorem bits_eq_oraclePrefix (A : Set ℕ) (n : ℕ) : bits A n = A.oraclePrefix n := by
  have h : Set.ExtendsOraclePrefix (bits A n) A := by
    rw [Set.extendsOraclePrefix_iff_memBool]
    intro i hi
    have he : A.memBool i = (bits A n).getD i false := by
      rw [getD_bits A (by simpa only [length_bits] using hi)]
      exact Bool.eq_iff_iff.mpr (Set.memBool_eq_true_iff.trans (A.mem_iff_boolIndicator i))
    simpa [List.getD, List.getElem?_eq_getElem hi] using he
  exact (h.isPrefix_oraclePrefix (by simp : (bits A n).length ≤ n)).eq_of_length (by simp)

/-- Take the high c.e. degree of the jump of the empty set in Corollary
4.6. The c.e. representative it supplies reduces one-one to R, so
Corollary 4.9 applies to its prefix set. -/
theorem immune_prefixSet_of_complete {R : Set ℕ}
    (h : ∀ A : Set ℕ, CE A → OneOneReducible (· ∈ A) (· ∈ R)) :
    Pi01Tour.Pi01Immune (prefixSet R) := by
  have hc : CE (∅ : Set ℕ).jump := isSigma_one_empty_iff_rePred.mp isSigma_one_jump
  have hh : Pi01Tour.HighAt 1 (∅ : Set ℕ).jump := by
    change (∅ : Set ℕ).jump.jump.oracle ≤ᵀ (∅ : Set ℕ).jump.jump.oracle
    exact TuringReducible.rfl
  obtain ⟨A, ha, _, hi⟩ := Pi01Tour.exists_immune_ce_rep hc hh
  exact Pi01Tour.immune_prefixSet_of_wtt (weakTruthTableReducible_of_oneOneReducible (h A ha)) hi

/-- For a computable stage choice s, the correct guesses are exactly
the strings agreeing with every approximation from s(length) onward.
The Tour proves this set is co-c.e. and contained in S(A). -/
theorem finite_correct_lengths {A : Set ℕ} (a : Pi01Tour.Approx A)
    (hi : Pi01Tour.Pi01Immune (prefixSet A)) {s : ℕ → ℕ} (hs : Computable s) :
    {n | a.Settled n (s n)}.Finite := by
  have hf : (a.persistent s).Finite := by
    by_contra hinf
    exact hi.2 _ (a.pi_one_persistent s hs) hinf (a.persistent_subset s)
  have hl := hf.image Pi01Tour.codeLen
  rw [a.lengths_persistent s] at hl
  exact hl.subset fun _ hn => a.modulus_le_iff.mpr hn

end MinimalIndices
