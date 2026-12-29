module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Lower asymptotic density on the natural numbers

These estimates for initial segments are independent of the choice of
numbering and of the computability libraries. -/

@[expose] public section
namespace MinimalIndices

open Filter
open scoped Classical

/-- The members of A strictly below n. -/
noncomputable def indicesBelow (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (· ∈ A)

theorem mem_indicesBelow {A : Set ℕ} {n x : ℕ} :
    x ∈ indicesBelow A n ↔ x < n ∧ x ∈ A := by
  simp [indicesBelow]

noncomputable def proportion (A : Set ℕ) (n : ℕ) : ℝ :=
  ((indicesBelow A n).card : ℝ) / n

/-- Lower asymptotic density, with the initial segment [0,n). -/
noncomputable def lowerDensity (A : Set ℕ) : ℝ :=
  liminf (proportion A) atTop

/-- Arbitrarily late gaps [m,2^m) suffice. At their right endpoints
the proportion is at most m / 2^m, which tends to zero. -/
theorem lowerDensity_eq_zero_of_gaps {A : Set ℕ}
    (h : ∀ N, ∃ m ≥ N, ∀ x, m ≤ x → x < 2^m → x ∉ A) :
    lowerDensity A = 0 := by
  let S := {b : ℝ | ∀ᶠ n in atTop, b ≤ proportion A n}
  have h0 : (0 : ℝ) ∈ S :=
    Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have upper : ∀ ⦃b : ℝ⦄, b ∈ S → b ≤ 0 := by
    intro b hb
    obtain ⟨r, hr⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, b ≤ proportion A n from hb)
    apply le_of_not_gt
    intro hbpos
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
    obtain ⟨u, hu⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hbpos))
    obtain ⟨m, hm, hgap⟩ := h (max r u)
    have hs : indicesBelow A (2^m) ⊆ Finset.range m := by
      intro x hx
      obtain ⟨hlt, ha⟩ := mem_indicesBelow.mp hx
      exact Finset.mem_range.mpr (lt_of_not_ge fun hle => hgap x hle hlt ha)
    have hc : (indicesBelow A (2^m)).card ≤ m := by
      simpa only [Finset.card_range] using Finset.card_le_card hs
    have hrm : r ≤ 2^m :=
      ((le_max_left _ _).trans hm).trans (Nat.lt_pow_self (by decide : 1 < 2)).le
    apply lt_irrefl b
    calc
      b ≤ proportion A (2^m) := hr _ hrm
      _ ≤ (m : ℝ) / ((2^m : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
      _ < b := by simpa using hu m ((le_max_right _ _).trans hm)
  change sSup S = 0
  exact le_antisymm (csSup_le ⟨0, h0⟩ fun _ hb => upper hb)
    (le_csSup ⟨0, upper⟩ h0)

/-- Any eventual lower bound for the proportions bounds the liminf. -/
theorem le_lowerDensity {A : Set ℕ} {b : ℝ}
    (hb : ∀ᶠ n in atTop, b ≤ proportion A n) : b ≤ lowerDensity A := by
  rw [lowerDensity, liminf_eq]
  refine le_csSup ⟨1, ?_⟩ hb
  intro r hr
  change ∀ᶠ n in atTop, r ≤ proportion A n at hr
  obtain ⟨n, hn, hle⟩ := ((eventually_gt_atTop (0 : ℕ)).and hr).exists
  apply hle.trans
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [proportion, div_le_iff₀ hpos, one_mul]
  apply Nat.cast_le.mpr
  have hs : indicesBelow A n ⊆ Finset.range n :=
    fun _ hx => Finset.mem_range.mpr (mem_indicesBelow.mp hx).1
  simpa only [Finset.card_range] using Finset.card_le_card hs

end MinimalIndices
