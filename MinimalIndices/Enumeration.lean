/-
SPDX-License-Identifier: Apache-2.0

Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
Authors: Alexey Milovanov

Adapted from ComputabilityTheory/Enumeration/{Approximation,Stage}.lean.
This port uses ordinary lists and adds a uniform search for computable list families.
-/
module
public import Mathlib.Computability.Halting

/-! # Finite stages for the reference numbering -/

@[expose] public section
namespace MinimalIndices.Enumeration

open Nat.Partrec (Code)

/-- The inputs whose coded computations halt within stage `s`. -/
def codeFiniteStage (c : Nat.Partrec.Code) (s : ℕ) : List ℕ :=
  (List.range s).filter fun x => (Code.evaln s c x).isSome

/-- Code finite stages are primitive recursive, uniformly in the code and stage. -/
lemma codeFiniteStage_primrec : Primrec₂ codeFiniteStage := by
  have h1 : Primrec fun arg : ℕ × (Code × ℕ) => (Code.evaln arg.2.2 arg.2.1 arg.1).isSome := by
    have h_args : Primrec fun arg : ℕ × (Code × ℕ) => ((arg.2.2, arg.2.1), arg.1) :=
      (Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd) |>.pair Primrec.fst
    exact Primrec.option_isSome.comp (Code.primrec_evaln.comp h_args)
  have h2 : PrimrecRel fun (x : ℕ) (p : Code × ℕ) => (Code.evaln p.2 p.1 x).isSome :=
    Primrec.primrecPred (h1.of_eq fun a => by simp)
  have h3 : Primrec₂ fun (L : List ℕ) (p : Code × ℕ) =>
      L.filter fun x => (Code.evaln p.2 p.1 x).isSome :=
    (PrimrecRel.listFilter h2).of_eq fun a => by simp
  exact h3.comp (Primrec.list_range.comp Primrec.snd) Primrec.id

/-- Membership in a code stage is exactly successful bounded evaluation at that stage. -/
lemma mem_codeFiniteStage {c : Nat.Partrec.Code} {s x : ℕ} :
    x ∈ codeFiniteStage c s ↔ ∃ y, y ∈ Code.evaln s c x := by
  dsimp [codeFiniteStage]
  rw [List.mem_filter, List.mem_range, Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, y, hy⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    have hlt := Code.evaln_bound hy
    exact ⟨hlt, y, hy⟩

/-- Successful computations persist at later code stages. -/
lemma codeFiniteStage_mono {c : Nat.Partrec.Code} {s t x : ℕ} (h : s ≤ t)
    (hx : x ∈ codeFiniteStage c s) :
    x ∈ codeFiniteStage c t := by
  rw [mem_codeFiniteStage] at hx ⊢
  rcases hx with ⟨y, hy⟩
  exact ⟨y, Code.evaln_mono h hy⟩

/-- List membership stays decidable uniformly in any primcodable type. -/
theorem mem_pr {α : Type*} [Primcodable α] :
    PrimrecRel (fun (x : α) (s : List α) => x ∈ s) := by
  have h : PrimrecRel (fun (s : List α) (x : α) => x ∈ s) := by
    have eq : PrimrecRel (@Eq α) := Primrec.eq
    exact eq.exists_mem_list.of_eq fun s x => by simp
  exact h.comp Primrec.snd Primrec.fst

/-- A parameter may select a different sequence of lists at each input.
No monotonicity of the sequence is needed for semidecidability. -/
theorem mem_some_stage {α β : Type*} [Primcodable α] [Primcodable β]
    {x : α → β} {s : α → ℕ → List β} (hx : Computable x) (hs : Computable₂ s) :
    REPred fun a => ∃ t, x a ∈ s a t := by
  obtain ⟨d, hd⟩ := (mem_pr (α := β)).computablePred
  have h := hd.comp ((hx.comp Computable.fst).pair hs)
  exact (Partrec.rfind h.partrec.to₂).dom_re.of_eq fun a => by
    refine Nat.rfind_dom.trans ?_
    simp

end MinimalIndices.Enumeration
