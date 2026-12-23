module
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Set.Finite.Basic
public import MinimalIndices.Enumeration

/-! # Acceptable numberings and finite stages

The reference numbering θ fixes W, K and FIN independently of φ. -/

@[expose] public section
namespace MinimalIndices

open Encodable Denumerable

/-! ## Numberings and uniformly c.e. families -/

abbrev CE {α : Type*} [Primcodable α] (A : Set α) : Prop := REPred (· ∈ A)

/-- A family of partial functions. We state uniform computability as Partrec₂ φ. -/
abbrev Numbering := ℕ → ℕ →. ℕ

def Acceptable (φ : Numbering) : Prop :=
  Partrec₂ φ ∧ ∀ ψ : Numbering, Partrec₂ ψ →
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e, φ (t e) = ψ e

def MIN (φ : Numbering) : Set ℕ :=
  {e | ∀ j < e, φ j ≠ φ e}

def code (e : ℕ) : Nat.Partrec.Code := Denumerable.ofNat Nat.Partrec.Code e

def θ (e : ℕ) : ℕ →. ℕ := (code e).eval

def W (e : ℕ) : Set ℕ := (θ e).Dom

def K : Set ℕ := {e | (θ e e).Dom}

def FIN : Set ℕ := {e | (W e).Finite}

variable {φ : Numbering} {A : Set ℕ}

-- Mathlib's s-m-n theorem and the ingredients for an injective translation.
export Nat.Partrec.Code (smn exists_code eval_part eval_curry primrec₂_curry curry_inj)

/-- Specializing one program gives distinct indices for distinct parameters. -/
theorem specialize (ψ : Numbering) (h : Partrec₂ ψ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧ ∀ e, θ (f e) = ψ e := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  refine ⟨fun e => encode (c.curry e), Primrec.encode.comp
    (primrec₂_curry.comp (.const c) .id), ?_, ?_⟩
  · exact fun _ _ he => (curry_inj (encode_injective he)).2
  · intro e
    funext x
    unfold θ code
    rw [ofNat_encode, eval_curry, hc]
    change (Part.bind (↑(decode₂ (ℕ × ℕ) (encode (e,x))) : Part (ℕ × ℕ)) fun p =>
      (ψ p.1 p.2).map encode) = ψ e x
    simp only [decode₂_encode, Part.coe_some, Part.bind_some]
    exact Part.map_id' encode_nat _

theorem acceptable_θ : Acceptable θ := by
  refine ⟨eval_part.comp ((Primrec.ofNat _).to_comp.comp .fst) .snd, ?_⟩
  intro ψ hψ
  obtain ⟨f, hf, _, he⟩ := specialize ψ hψ
  exact ⟨f, hf.to_comp, he⟩

/-- In the construction t m will be the last index of the interval I_{2m}. -/
theorem acceptable_iff_translates_θ (hφ : Partrec₂ φ) :
    Acceptable φ ↔ ∃ t : ℕ → ℕ, Computable t ∧ ∀ m, φ (t m) = θ m := by
  refine ⟨fun h => h.2 θ acceptable_θ.1, ?_⟩
  rintro ⟨t, ht, he⟩
  refine ⟨hφ, fun ψ hψ => ?_⟩
  obtain ⟨s, hs, h⟩ := acceptable_θ.2 ψ hψ
  exact ⟨t ∘ s, ht.comp hs, fun e => (he (s e)).trans (h e)⟩

/-- Webb’s characterization by program domains, expressed using Mathlib’s REPred. -/
theorem ce_iff_exists_index : CE A ↔ ∃ e, W e = A := by
  constructor
  · intro h
    have h₀ := Partrec.map h (Computable.const (0 : ℕ)).to₂
    obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp h₀)
    refine ⟨encode c, ?_⟩
    ext x
    change ((code (encode c)).eval x).Dom ↔ x ∈ A
    simp [code, hc, Part.assert]
  · rintro ⟨e, rfl⟩
    exact (Partrec.nat_iff.mpr (exists_code.mpr ⟨code e, rfl⟩)).dom_re

/-- Apply to the enumeration of D, or to a sequence of finite graphs. -/
theorem ce_of_stages {α : Type*} [Primcodable α] {s : ℕ → List α}
    (hs : Computable s) : CE {x : α | ∃ t, x ∈ s t} := by
  exact Enumeration.mem_some_stage (s := fun _ : α => s)
    Computable.id (hs.comp Computable.snd)

/-- Uniformity matters. A separate existence proof for each e would not suffice. -/
theorem uniform_index {V : ℕ → Set ℕ}
    (hV : REPred (fun p : ℕ × ℕ => p.2 ∈ V p.1)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧ ∀ e, W (f e) = V e := by
  let ψ : Numbering := fun e x => Part.assert (x ∈ V e) fun _ => Part.some 0
  have hψ : Partrec₂ ψ := by
    refine (Partrec.map hV (Computable.const (0 : ℕ)).to₂).of_eq ?_
    intro p
    apply Part.ext
    simp [ψ, Part.assert, Part.mem_map_iff]
  obtain ⟨f, hf, hi, he⟩ := specialize ψ hψ
  refine ⟨f, hf, hi, fun e => ?_⟩
  ext x
  change (θ (f e) x).Dom ↔ x ∈ V e
  rw [he]
  simp [ψ, Part.assert]

theorem manyOne_K_of_ce (hA : CE A) : ManyOneReducible (· ∈ A) (· ∈ K) := by
  let V := fun e : ℕ => { _x : ℕ | e ∈ A }
  have hV : REPred (fun p : ℕ × ℕ => p.2 ∈ V p.1) := Partrec.comp hA Computable.fst
  obtain ⟨f, hf, _, he⟩ := uniform_index hV
  refine ⟨f, hf.to_comp, fun e => ?_⟩
  change e ∈ A ↔ f e ∈ W (f e)
  rw [he]
  rfl

theorem ce_K : CE K := by
  exact (eval_part.comp (Primrec.ofNat _).to_comp Computable.id).dom_re

/-! ## Finite stages

We use the stage convention of A. Milovanov, ComputabilityTheory,
Enumeration/Approximation.lean. The list is in numerical order, so we
use monotonicity of membership when comparing stages.
-/

def θs (e s x : ℕ) : Option ℕ := Nat.Partrec.Code.evaln s (code e) x

def Ws (e s : ℕ) : List ℕ :=
  (List.range s).filter fun x => (θs e s x).isSome

theorem θs_mono {e s t x y : ℕ} (hst : s ≤ t) (hy : y ∈ θs e s x) :
    y ∈ θs e t x :=
  Nat.Partrec.Code.evaln_mono (c := code e) (n := x) hst hy

theorem mem_θ_iff (e x y : ℕ) : y ∈ θ e x ↔ ∃ s, y ∈ θs e s x :=
  Nat.Partrec.Code.evaln_complete (c := code e) (n := x) (x := y)

theorem Ws_primrec : Primrec₂ Ws := by
  exact Enumeration.codeFiniteStage_primrec.comp
    ((Primrec.ofNat _).comp Primrec.fst) Primrec.snd

theorem Ws_nodup (e s : ℕ) : (Ws e s).Nodup := by
  exact List.nodup_range.filter _

theorem Ws_mono {s t : ℕ} (e : ℕ) (hst : s ≤ t) :
    ∀ x ∈ Ws e s, x ∈ Ws e t := by
  exact fun _ hx => Enumeration.codeFiniteStage_mono hst hx

theorem mem_W_iff (e x : ℕ) : x ∈ W e ↔ ∃ s, x ∈ Ws e s := by
  change (θ e x).Dom ↔ ∃ s, x ∈ Enumeration.codeFiniteStage (code e) s
  simp only [Part.dom_iff_mem, mem_θ_iff, Enumeration.mem_codeFiniteStage, θs]
  exact exists_comm

/-- A finite part of the limit of an increasing enumeration appears at one stage. -/
theorem common_stage {α : Type*} {s : ℕ → List α} {A : Set α}
    (hm : ∀ ⦃i j⦄, i ≤ j → ∀ x ∈ s i, x ∈ s j)
    (hl : ∀ x, x ∈ A ↔ ∃ i, x ∈ s i) (T : Finset α) (hT : ↑T ⊆ A) :
    ∃ i, ∀ x ∈ T, x ∈ s i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨i, hi⟩ := (hl a).mp (hT (Finset.mem_insert_self _ _))
    obtain ⟨j, hj⟩ := ih (fun _ hx => hT (Finset.mem_insert_of_mem hx))
    refine ⟨max i j, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm (le_max_left _ _) _ hi
    · exact hm (le_max_right _ _) _ (hj x hx)

/-- The same criterion applies to W and to the auxiliary sets V. -/
theorem finite_iff_bounded {s : ℕ → List ℕ} {A : Set ℕ}
    (hn : ∀ i, (s i).Nodup)
    (hm : ∀ ⦃i j⦄, i ≤ j → ∀ x ∈ s i, x ∈ s j)
    (hl : ∀ x, x ∈ A ↔ ∃ i, x ∈ s i) :
    A.Finite ↔ ∃ b, ∀ i, (s i).length ≤ b := by
  constructor
  · intro h
    refine ⟨h.toFinset.card, fun i => ?_⟩
    rw [← List.toFinset_card_of_nodup (hn i)]
    exact Finset.card_le_card fun x hx =>
      h.mem_toFinset.mpr ((hl x).mpr ⟨i, List.mem_toFinset.mp hx⟩)
  · rintro ⟨b, hb⟩
    by_contra h
    obtain ⟨T, ht, he⟩ := Set.Infinite.exists_subset_card_eq h (b + 1)
    obtain ⟨i, hi⟩ := common_stage hm hl T ht
    have hle : T.card ≤ (s i).toFinset.card :=
      Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hi x hx)
    rw [List.toFinset_card_of_nodup (hn i), he] at hle
    exact Nat.not_succ_le_self b (hle.trans (hb i))

theorem mem_FIN_iff (e : ℕ) : e ∈ FIN ↔ ∃ b, ∀ s, (Ws e s).length ≤ b := by
  exact finite_iff_bounded (Ws_nodup e) (fun _ _ => Ws_mono e) (mem_W_iff e)

end MinimalIndices
