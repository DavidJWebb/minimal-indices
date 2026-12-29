module
public import MinimalIndices.Immunity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Lower asymptotic density and Kolmogorov numberings

We count on [0,n). A single missing point in a block of minimal indices
forces a gap on one side of it. The growth of the endpoints makes either
gap long enough. In contrast, a linearly bounded translation of the
constant functions gives a positive lower bound on density. -/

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

namespace Construction

theorem endpoint_double_exp (n : ℕ) : 2^(2^endpoint n) < endpoint (n+1) := by
  let p := endpoint n
  have hc : 2^(2^p) ≤ Rows.colors p (p+1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos p))
  have hpos : 0 < Rows.colors p (p+1) := Nat.two_pow_pos _
  have hb (r : ℕ) : Rows.colors p (p+1) ≤ Rows.bound p (p+1) (width p r) := by
    have hex : 1 ≤ Rows.colors p (p+1) * (width p r - 1) :=
      Nat.mul_pos hpos (by have := width_ge_three p r; omega)
    exact (pow_one _).symm.le.trans (Nat.pow_le_pow_right hpos hex)
  change 2^(2^p) < p + (3 + Rows.bound p (p+1) (width p (2*n+1)))
  exact lt_of_le_of_lt (hc.trans (hb (2*n+1))) (by omega)

/-- In a single interval, omitting the point 2^p forces a gap on
one side or the other. This uses convexity only within that interval. -/
private theorem block_gap {A : Set ℕ} {p q a b : ℕ} (h : Block A p q a b)
    (hq : 2^(2^p) < q) (hmiss : 2^p ∉ A) :
    ∃ m ≥ p, ∀ x, m ≤ x → x < 2^m → x ∉ A := by
  have hp : p < 2^p := Nat.lt_pow_self (by decide)
  have hp' : 2^p < 2^(2^p) := Nat.lt_pow_self (by decide)
  by_cases ha : a ≤ 2^p
  · have hb : b ≤ 2^p := le_of_not_gt fun hlt =>
      hmiss ((h _ hp.le (hp'.trans hq)).mpr ⟨ha, hlt⟩)
    refine ⟨2^p, hp.le, fun x hlo hhi hx => ?_⟩
    exact not_lt_of_ge (hb.trans hlo) ((h x (hp.le.trans hlo) (hhi.trans hq)).mp hx).2
  · refine ⟨p, le_rfl, fun x hlo hhi hx => ?_⟩
    exact ha (((h x hlo (hhi.trans (hp'.trans hq))).mp hx).1.trans hhi.le)

theorem φ_MIN_gaps (N : ℕ) :
    ∃ m ≥ N, ∀ x, m ≤ x → x < 2^m → x ∉ MIN φ := by
  have hf : Primrec (fun n => 2^endpoint n) := Rows.pow_pr.comp (.const 2) endpoint_pr
  have hle (n : ℕ) : n ≤ 2^endpoint n :=
    (le_endpoint n).trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  obtain ⟨n, hn, hmiss⟩ := φ_MIN_pi01Immune.omits hf hle N
  obtain ⟨T, ht⟩ := Schedule.leftward.stabilizes
  have gap : ∃ m ≥ endpoint n, ∀ x, m ≤ x → x < 2^m → x ∉ MIN φ := by
    rcases shape φ_graph ht n with hb | hb <;>
      exact block_gap hb (endpoint_double_exp n) hmiss
  obtain ⟨m, hm, hgap⟩ := gap
  exact ⟨m, hn.trans ((le_endpoint n).trans hm), hgap⟩

/-- The second additional theorem, for exactly the witness of Theorem 3.1. -/
theorem φ_MIN_lowerDensity : lowerDensity (MIN φ) = 0 :=
  lowerDensity_eq_zero_of_gaps φ_MIN_gaps

end Construction

/-- A computable numbering admitting linearly bounded computable
translations. The bound (i+1)c allows a constant term at index zero. -/
def Kolmogorov (ψ : Numbering) : Prop :=
  Partrec₂ ψ ∧ ∀ ξ : Numbering, Partrec₂ ξ →
    ∃ t : ℕ → ℕ, Computable t ∧ (∀ i, ψ (t i) = ξ i) ∧
      ∃ c : ℕ, 0 < c ∧ ∀ i, t i < (i+1)*c

theorem Kolmogorov.acceptable {ψ : Numbering} (h : Kolmogorov ψ) : Acceptable ψ := by
  refine ⟨h.1, fun ξ hξ => ?_⟩
  obtain ⟨t, ht, he, _⟩ := h.2 ξ hξ
  exact ⟨t, ht, he⟩

/-- Count the distinct least indices of the constant functions.
Only the translation for this one family is needed. -/
theorem Kolmogorov.count_minima {ψ : Numbering} (h : Kolmogorov ψ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n, n / c ≤ (indicesBelow (MIN ψ) n).card := by
  let ξ : Numbering := fun i _ => Part.some i
  have hc : Partrec₂ ξ := Computable.fst.partrec
  obtain ⟨t, _, ht, c, hpos, hbound⟩ := h.2 ξ hc
  choose j hj using fun i => least_index ψ (t i)
  have he (i : ℕ) : ψ (j i) = ξ i := (hj i).2.2.trans (ht i)
  have hi : Function.Injective j := by
    intro a b hab
    have hab' : ξ a = ξ b := by rw [← he, ← he, hab]
    have hval : a ∈ ξ b 0 := by rw [← hab']; exact Part.mem_some_iff.mpr rfl
    exact Part.mem_some_iff.mp hval
  refine ⟨c, hpos, fun n => ?_⟩
  have hs : (Finset.range (n/c)).image j ⊆ indicesBelow (MIN ψ) n := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    have hle : (i+1)*c ≤ n :=
      (Nat.mul_le_mul_right c (Finset.mem_range.mp hi')).trans (Nat.div_mul_le_self n c)
    exact mem_indicesBelow.mpr ⟨lt_of_le_of_lt (hj i).1 ((hbound i).trans_le hle), (hj i).2.1⟩
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_range] using
    Finset.card_le_card hs

private theorem le_lowerDensity {A : Set ℕ} {b : ℝ}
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

/-- The positive lower-density bound used to rule out Kolmogorov
numberings. If the constant functions translate with bound c(i+1),
then every prefix of length n ≥ c has density at least 1/(2c). -/
theorem Kolmogorov.positive_lowerDensity {ψ : Numbering} (h : Kolmogorov ψ) :
    0 < lowerDensity (MIN ψ) := by
  obtain ⟨c, hc, hcount⟩ := h.count_minima
  have hc' : (0 : ℝ) < ((2*c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hc)
  apply lt_of_lt_of_le (div_pos (show (0 : ℝ) < 1 from zero_lt_one) hc')
  apply le_lowerDensity
  refine eventually_atTop.2 ⟨c, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (hc.trans_le hn)
  rw [proportion, div_le_div_iff₀ hc' hn', one_mul, ← Nat.cast_mul, Nat.cast_le]
  have hdiv := Nat.div_pos hn hc
  have hmin := hcount n
  calc
    n ≤ (n/c + 1)*c := by
      have hsum := Nat.mod_add_div n c
      have hrem := Nat.mod_lt n hc
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n/c) c]
      omega
    _ ≤ ((indicesBelow (MIN ψ) n).card + (indicesBelow (MIN ψ) n).card)*c :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← Nat.mul_two, Nat.mul_assoc]

/-- The counterexample to Meyer’s question is not a Kolmogorov numbering. -/
theorem Construction.φ_not_kolmogorov : ¬ Kolmogorov Construction.φ := by
  intro h
  exact ne_of_gt h.positive_lowerDensity Construction.φ_MIN_lowerDensity

end MinimalIndices
