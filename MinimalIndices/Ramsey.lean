/-
SPDX-License-Identifier: CC-BY-4.0

Based on Liuning Peng, TensorSliceObstructions.lean, "MulticolorRamsey".
https://gist.github.com/Magicalliuning/ad96f8b7fd123b312ef1cfec2d915420/dc4a68fcb94c1be1d2d5a65c25dcb08894fd7910
This file, including the adaptation, is licensed under CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/
This version uses positive target sizes d i + 1, and specializes to vertices in ℕ.
-/
module
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

/-! # A finite Ramsey bound for ordered pairs -/

@[expose] public section
namespace MinimalIndices

open Finset

def HomogeneousPairs (f : ℕ → ℕ → ℕ) (H : Finset ℕ) : Prop :=
  ∃ c : ℕ, ∀ i ∈ H, ∀ j ∈ H, i < j → f i j = c

def ramseyBound (c k : ℕ) : ℕ := c ^ (c * (k - 1))

/-- Removing the least vertex leaves a large fiber of one color. Reduce the
target for that color by one and add the vertex back if that color wins. -/
private theorem ramseyAux {c : ℕ} (hc : 2 ≤ c) (g : ℕ → ℕ → Fin c) (m : ℕ) :
    ∀ (d : Fin c → ℕ) (S : Finset ℕ), (∑ i, d i) = m → c ^ m ≤ S.card →
      ∃ i : Fin c, ∃ T ⊆ S, T.card = d i + 1 ∧
        ∀ x ∈ T, ∀ y ∈ T, x < y → g x y = i := by
  induction m with
  | zero =>
    intro d S hd hS
    let i : Fin c := ⟨0, by omega⟩
    have hi : d i = 0 := sum_eq_zero_iff.mp hd i (mem_univ i)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by simpa using hS)
    exact ⟨i, {v}, singleton_subset_iff.mpr hv, by simp [hi], by simp⟩
  | succ m ih =>
    intro d S hd hS
    have hpow : 1 ≤ c ^ m := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ'] at hS
    have hmul : c ≤ c * c ^ m := Nat.le_mul_of_pos_right _ hpow
    let v := S.min' (card_pos.mp (by omega))
    have hv : v ∈ S := S.min'_mem _
    by_cases hz : ∃ i, d i = 0
    · obtain ⟨i, hi⟩ := hz
      exact ⟨i, {v}, singleton_subset_iff.mpr hv, by simp [hi], by simp⟩
    have hsize : (univ : Finset (Fin c)).card * (c ^ m - 1) < (S.erase v).card := by
      rw [card_univ, Fintype.card_fin, card_erase_of_mem hv, Nat.mul_sub_left_distrib, mul_one]
      omega
    obtain ⟨i, _, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := g v) (fun _ _ => mem_univ _) hsize
    let U := (S.erase v).filter (fun y => g v y = i)
    have hu : c ^ m ≤ U.card := by
      change c ^ m - 1 < U.card at hi
      omega
    let d' := Function.update d i (d i - 1)
    have hpos : d i ≠ 0 := fun h => hz ⟨i, h⟩
    have hd' : ∑ j, d' j = m := by
      rw [← add_sum_erase _ _ (mem_univ i)] at hd ⊢
      have hrest : ∑ j ∈ univ.erase i, d' j = ∑ j ∈ univ.erase i, d j := by
        refine sum_congr rfl (fun j hj => ?_)
        exact Function.update_of_ne (mem_erase.mp hj).1 _ _
      rw [hrest, show d' i = d i - 1 from Function.update_self ..]
      omega
    obtain ⟨j, T, hT, hcard, hmono⟩ := ih d' U hd' hu
    have ht : T ⊆ S.erase v := hT.trans (filter_subset _ _)
    have hs : T ⊆ S := ht.trans (erase_subset _ _)
    by_cases he : j = i
    · subst j
      have hvt : v ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
      refine ⟨i, insert v T, insert_subset hv hs, ?_, ?_⟩
      · rw [card_insert_of_notMem hvt, hcard]
        simp only [d', Function.update_self]
        omega
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
        · exact (lt_irrefl _ hxy).elim
        · exact (mem_filter.mp (hT hy)).2
        · exact (not_lt_of_ge (S.min'_le x (hs hx)) hxy).elim
        · exact hmono _ hx _ hy hxy
    · exact ⟨j, T, hs, by simpa [d', Function.update_of_ne he] using hcard, hmono⟩

theorem finite_ramsey_pairs {c k : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    (S : Finset ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, i < j → f i j < c)
    (hS : ramseyBound c k ≤ S.card) :
    ∃ H : Finset ℕ, H ⊆ S ∧ k ≤ H.card ∧ HomogeneousPairs f H := by
  let g : ℕ → ℕ → Fin c := fun i j => ⟨f i j % c, Nat.mod_lt _ (by omega)⟩
  obtain ⟨a, H, hH, hcard, hmono⟩ := ramseyAux hc g (c * (k - 1))
    (fun _ => k - 1) S (by simp [sum_const]) hS
  refine ⟨H, hH, by omega, a.val, fun i hi j hj hij => ?_⟩
  have h := congrArg Fin.val (hmono i hi j hj hij)
  simpa [g, Nat.mod_eq_of_lt (hf i (hH hi) j (hH hj) hij)] using h

end MinimalIndices
