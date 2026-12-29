import MinimalIndices.Immunity
import MinimalIndices.LowerDensity

/-! # Lower asymptotic density and Kolmogorov numberings

A missing point in a block of minimal indices forces a gap on one side.
The growth of the endpoints makes either gap long enough. For a Kolmogorov
numbering a linearly bounded translation of the constant functions gives
a positive lower bound on the density of minimal indices. -/

namespace MinimalIndices

open Filter
open scoped Classical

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
