module
public import MinimalIndices.Jump

/-! # Truth tables and weak truth tables -/

@[expose] public section
namespace MinimalIndices

open Encodable

variable {A B C : Set ℕ}

/-! ## Truth tables and oracle computations

A use u means that every query is strictly below u. A table can read the
whole prefix, even if the original procedure asked only a few questions.
The decoder in a wtt reduction may diverge on an incorrect prefix.
-/

noncomputable def bits (B : Set ℕ) (u : ℕ) : List Bool :=
  (List.range u).map B.boolIndicator

def TTReducible (A B : Set ℕ) : Prop :=
  ∃ u : ℕ → ℕ, Computable u ∧
    ∃ d : ℕ → List Bool → Bool, Computable₂ d ∧
      ∀ x, d x (bits B (u x)) = A.boolIndicator x

def WTTReducible (A B : Set ℕ) : Prop :=
  ∃ u : ℕ → ℕ, Computable u ∧
    ∃ d : ℕ → List Bool →. Bool, Partrec₂ d ∧
      ∀ x, A.boolIndicator x ∈ d x (bits B (u x))

scoped infix:50 " ≤ᵗᵗ " => TTReducible
scoped infix:50 " ≤ʷᵗᵗ " => WTTReducible

def TTEquiv (A B : Set ℕ) : Prop := A ≤ᵗᵗ B ∧ B ≤ᵗᵗ A
def WTTEquiv (A B : Set ℕ) : Prop := A ≤ʷᵗᵗ B ∧ B ≤ʷᵗᵗ A

scoped infix:50 " ≡ᵗᵗ " => TTEquiv
scoped infix:50 " ≡ʷᵗᵗ " => WTTEquiv

/-- All oracle answers of a fixed length, in a computable order. -/
def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (binaryWords n).map (false :: ·) ++ (binaryWords n).map (true :: ·)

theorem binaryWords_pr : Primrec binaryWords := by
  let step := fun (_ : ℕ) (xs : List (List Bool)) =>
    xs.map (false :: ·) ++ xs.map (true :: ·)
  have hs : Primrec₂ step := Primrec.list_append.comp
    (Primrec.list_map .snd (Primrec.list_cons.comp (.const false) .snd))
    (Primrec.list_map .snd (Primrec.list_cons.comp (.const true) .snd))
  refine (Primrec.nat_rec₁ [[]] hs).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, binaryWords, step]

@[simp] theorem mem_binaryWords {σ : List Bool} {n : ℕ} :
    σ ∈ binaryWords n ↔ σ.length = n := by
  induction n generalizing σ with
  | zero => simp [binaryWords]
  | succ n ih =>
    cases σ with
    | nil => simp [binaryWords]
    | cons b σ => cases b <;> simp [binaryWords, ih]

@[simp] theorem length_bits (B : Set ℕ) (n : ℕ) : (bits B n).length = n := by
  simp [bits]

/-- A finite-oracle machine has unlimited running time. Any answer already
obtained persists when a longer initial segment is supplied. -/
def Persistent (M : LIS.Machine) : Prop :=
  ∀ (x : ℕ) (σ τ : LIS.Word) (y : ℕ), σ <+: τ → y ∈ M (x, σ) → y ∈ M (x, τ)

private def bitVal (b : Bool) : ℕ := if b then 1 else 0
private def readBit (n : ℕ) : Bool := decide (n = 1)

private theorem bitVal_pr : Primrec bitVal :=
  Primrec.ite (Primrec.eq.comp .id (.const true)) (.const 1) (.const 0)

private theorem readBit_pr : Primrec readBit :=
  (Primrec.eq.comp .id (.const 1)).decide

private theorem read_initial (A : Set ℕ) (n : ℕ) :
    (LIS.initial (χ A) n).map readBit = bits A n := by
  simp only [LIS.initial, bits, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [χ, readBit]

private theorem initial_bits (A : Set ℕ) (n : ℕ) :
    (bits A n).map bitVal = LIS.initial (χ A) n := by
  simp [LIS.initial, bits, Function.comp_def, χ, bitVal]

/-- The binary tree compactness argument used for total functionals. -/
private theorem finite_bar {P : List Bool → Prop}
    (up : ∀ ⦃s t⦄, s <+: t → P s → P t)
    (bar : ∀ X : Set ℕ, ∃ n, P (bits X n)) :
    ∃ n, ∀ s ∈ binaryWords n, P s := by
  classical
  let good := fun s : List Bool => ∃ n : ℕ, ∀ t : List Bool, s <+: t → n ≤ t.length → P t
  have step (s : List Bool) : ∃ b : Bool, ¬good s → ¬good (s ++ [b]) := by
    by_cases h : good (s ++ [false])
    · refine ⟨true, fun hs ht => hs ?_⟩
      obtain ⟨i, hi⟩ := h
      obtain ⟨j, hj⟩ := ht
      refine ⟨max (s.length+1) (max i j), ?_⟩
      rintro _ ⟨xs, rfl⟩ hl
      rw [List.length_append] at hl
      cases xs with
      | nil => simp at hl
      | cons b xs =>
        cases b
        · exact hi _ ⟨xs, by simp⟩ (by rw [List.length_append]; omega)
        · exact hj _ ⟨xs, by simp⟩ (by rw [List.length_append]; omega)
    · exact ⟨false, fun _ => h⟩
  choose next hnext using step
  have root : good [] := by
    by_contra h
    let seq : ℕ → List Bool := Nat.rec [] fun _ s => s ++ [next s]
    let X := {i : ℕ | next (seq i) = true}
    have hseq (n : ℕ) : seq n = bits X n ∧ ¬good (seq n) := by
      induction n with
      | zero => exact ⟨rfl, h⟩
      | succ n ih =>
        refine ⟨?_, hnext _ ih.2⟩
        have hb : next (seq n) = X.boolIndicator n :=
          Bool.eq_iff_iff.mpr (X.mem_iff_boolIndicator n)
        change seq n ++ [next (seq n)] = _
        rw [hb, ih.1]
        simp [bits, List.range_succ]
    obtain ⟨n, hp⟩ := bar X
    exact (hseq n).2 ⟨0, fun _ hst _ => up hst ((hseq n).1.symm ▸ hp)⟩
  obtain ⟨n, hn⟩ := root
  exact ⟨n, fun s hs => hn s (by simp) (mem_binaryWords.mp hs).ge⟩

/-- Search for the first length at which every prefix gives an answer. -/
private theorem functionalUse (Φ : LIS.Functional)
    (ht : ∀ X : Set ℕ, ∃ Y : Set ℕ, Φ.Computes (χ X) (χ Y)) :
    ∃ u : ℕ → ℕ, Computable u ∧ ∀ x σ, σ ∈ binaryWords (u x) →
      (Φ.eval (x, σ.map bitVal)).isSome := by
  let ok := fun x (σ : List Bool) => (Φ.eval (x, σ.map bitVal)).isSome
  have ho : Computable₂ ok := Primrec.option_isSome.to_comp.comp
    (Φ.comp.comp (Computable.fst.pair ((LIS.map_computable bitVal_pr.to_comp).comp .snd)))
  let check := fun x n => (binaryWords n).all (ok x)
  have hc : Computable₂ check := by
    have all : Primrec (fun l : List Bool => l.all id) := Primrec.list_all .id .snd
    have hm := mapWith (binaryWords_pr.to_comp.comp (Computable.snd (α := ℕ)))
      (f := fun p σ => ok p.1 σ) (ho.comp (.comp .fst .fst) .snd)
    exact (all.to_comp.comp hm).of_eq fun p => by simp [check]
  have hex (x : ℕ) : ∃ n, check x n := by
    simp only [check, List.all_eq_true]
    apply finite_bar
    · intro s t hst hs
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
      exact Option.isSome_iff_exists.mpr ⟨a, Φ.persists (hst.map bitVal) ha⟩
    · intro X
      obtain ⟨Y, hy⟩ := ht X
      obtain ⟨n, hn⟩ := hy x
      exact ⟨n, Option.isSome_iff_exists.mpr ⟨χ Y x, by rw [initial_bits]; exact hn⟩⟩
  let search := fun x => Nat.rfind (fun n => Part.some (check x n))
  have dom (x : ℕ) : (search x).Dom := by
    obtain ⟨n, hn⟩ := hex x
    exact Nat.rfind_dom.mpr ⟨n, Part.mem_some_iff.mpr hn.symm, fun {_} _ => trivial⟩
  refine ⟨fun x => (search x).get (dom x),
    (Partrec.rfind hc.partrec₂).of_eq_tot (fun x => Part.get_mem (dom x)), fun x => ?_⟩
  exact List.all_eq_true.mp (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (dom x)))).symm

/-- A single functional works on all binary oracles. Compactness gives
a common use for each input, and a finite search finds one effectively. -/
theorem tt_iff_total_functional :
    A ≤ᵗᵗ B ↔ ∃ Φ : LIS.Functional,
      Φ.Computes (χ B) (χ A) ∧
      ∀ X : Set ℕ, ∃ Y : Set ℕ, Φ.Computes (χ X) (χ Y) := by
  constructor
  · rintro ⟨u, hu, d, hd, he⟩
    let D : LIS.Decoder := {
      use := u
      read := fun x w => bitVal (d x (w.map readBit))
      use_comp := hu
      read_comp := bitVal_pr.to_comp.comp
        (hd.comp .fst ((LIS.map_computable readBit_pr.to_comp).comp .snd)) }
    refine ⟨D.functional, LIS.Decoder.functional_computes ?_, fun X => ?_⟩
    · intro x
      change bitVal (d x ((LIS.initial (χ B) (u x)).map readBit)) = χ A x
      rw [read_initial, he]
      rfl
    · let Y := {x | d x (bits X (u x)) = true}
      refine ⟨Y, LIS.Decoder.functional_computes (fun x => ?_)⟩
      change bitVal (d x ((LIS.initial (χ X) (u x)).map readBit)) = χ Y x
      rw [read_initial]
      exact congrArg bitVal (Bool.eq_iff_iff.mpr (Y.mem_iff_boolIndicator x))
  · rintro ⟨Φ, he, ht⟩
    obtain ⟨u, hu, ha⟩ := functionalUse Φ ht
    refine ⟨u, hu, fun x σ => readBit ((Φ.eval (x, σ.map bitVal)).getD 0),
      readBit_pr.to_comp.comp (Computable.option_getD (Φ.comp.comp
        (Computable.fst.pair ((LIS.map_computable bitVal_pr.to_comp).comp .snd))) (.const 0)),
      fun x => ?_⟩
    obtain ⟨n, hn⟩ := he x
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ha x (bits B (u x)) (by simp))
    rw [initial_bits] at hb
    have h₁ := Φ.persists (LIS.initial_prefix _ (le_max_left n (u x))) hn
    have h₂ := Φ.persists (LIS.initial_prefix _ (le_max_right n (u x))) hb
    have eq := Option.some.inj (h₂.symm.trans h₁)
    simp [initial_bits, hb, eq, readBit, χ]

theorem wtt_iff_bounded_machine :
    A ≤ʷᵗᵗ B ↔ ∃ M : LIS.Machine, Partrec M ∧ Persistent M ∧
      ∃ u : ℕ → ℕ, Computable u ∧
        ∀ x, χ A x ∈ M (x, LIS.initial (χ B) (u x)) := by
  constructor
  · rintro ⟨u, hu, d, hd, he⟩
    let M : LIS.Machine := fun p =>
      if u p.1 ≤ p.2.length then
        (d p.1 ((p.2.take (u p.1)).map readBit)).map bitVal
      else Part.none
    refine ⟨M, ?_, ?_, u, hu, fun x => ?_⟩
    · have ok : Computable (fun p : ℕ × LIS.Word => decide (u p.1 ≤ p.2.length)) :=
        Primrec.nat_le.decide.to_comp.comp (hu.comp .fst) (Computable.list_length.comp .snd)
      have inp : Computable (fun p : ℕ × LIS.Word => (p.2.take (u p.1)).map readBit) :=
        (LIS.map_computable readBit_pr.to_comp).comp
          (Primrec.list_take.to_comp.comp (hu.comp .fst) .snd)
      have out := (hd.comp Computable.fst inp).map
        (g := fun _ b => bitVal b) (bitVal_pr.to_comp.comp .snd)
      exact (Partrec.cond ok out Partrec.none).of_eq fun p => by simp [M, Bool.cond_eq_ite]
    · intro x σ τ y hst hy
      change y ∈ M (x, σ) at hy
      by_cases hl : u x ≤ σ.length
      · have ht := hl.trans hst.length_le
        obtain ⟨v, rfl⟩ := hst
        simpa only [M, ite_eq_left ht, List.take_append_of_le_length hl] using
          (show y ∈ (d x ((σ.take (u x)).map readBit)).map bitVal by
            simpa only [M, ite_eq_left hl] using hy)
      · simp [M, hl] at hy
    · have hi : (LIS.initial (χ B) (u x)).take (u x) = LIS.initial (χ B) (u x) :=
        List.take_of_length_le (by simp)
      simp only [M, LIS.initial_length, le_refl, ite_true, hi, read_initial]
      exact (Part.mem_map_iff _).mpr ⟨_, he x, rfl⟩
  · rintro ⟨M, hm, _, u, hu, he⟩
    have inp := LIS.map_computable bitVal_pr.to_comp
    have p := (hm.comp (Computable.fst.pair (inp.comp Computable.snd))).map
      (g := fun _ y => readBit y) (readBit_pr.to_comp.comp .snd)
    refine ⟨u, hu, _, p.to₂, fun x => ?_⟩
    refine (Part.mem_map_iff _).mpr ⟨χ A x, ?_, ?_⟩
    · simpa only [initial_bits] using he x
    · simp [readBit, χ]

/-- A finite truth table consists of a use and the rows on which it returns true. -/
abbrev TruthTable := ℕ × List (List Bool)

def readTable (T : TruthTable) (σ : List Bool) : Bool :=
  T.2.contains (σ.take T.1)

/-- Enumerate partial table producers. Every output code decodes to a table. -/
def tableAt (e s x : ℕ) : Option TruthTable :=
  (θs e s x).map (LIS.unpack (A := TruthTable))

theorem tableAt_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ => tableAt p.1 p.2.1 p.2.2) := by
  exact Primrec.option_map (Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.fst.comp .snd).pair ((Primrec.ofNat _).comp .fst)).pair (.comp .snd .snd)))
    (LIS.unpack_pr.comp .snd)

theorem tableAt_mono {e s t x : ℕ} {T : TruthTable}
    (hst : s ≤ t) (h : tableAt e s x = some T) : tableAt e t x = some T := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨y, θs_mono hst hy, rfl⟩

private theorem readTable_pr : Primrec₂ readTable := by
  have hmem : Primrec₂ fun (xs : List (List Bool)) (σ : List Bool) => xs.contains σ := by
    have h : Primrec₂ (fun (s t : List Bool) => s == t) :=
      Primrec.eq.decide.of_eq (by intro s t; apply Bool.eq_iff_iff.mpr; simp)
    simp only [List.contains_eq_any_beq]
    exact Primrec.list_any .fst (h.comp (.comp .snd .fst) .snd)
  exact hmem.comp (.comp .snd .fst) (Primrec.list_take.comp (.comp .fst .fst) .snd)

/-- Each R_e waits for its own finite batch of tables. The quantifier
over x below expresses totality of the chosen producer. -/
theorem tt_iff_table_index :
    A ≤ᵗᵗ B ↔ ∃ e : ℕ, ∀ x : ℕ, ∃ s : ℕ, ∃ T : TruthTable,
      tableAt e s x = some T ∧ readTable T (bits B T.1) = A.boolIndicator x := by
  constructor
  · rintro ⟨u, hu, d, hd, he⟩
    let T := fun x => (u x, (binaryWords (u x)).filter (d x))
    have ht : Computable T := hu.pair (filterWith (binaryWords_pr.to_comp.comp hu) hd)
    obtain ⟨c, hc⟩ := exists_code.mp
      (Partrec.nat_iff.mp (Computable.encode.comp ht).partrec)
    refine ⟨encode c, fun x => ?_⟩
    have hy : encode (T x) ∈ θ (encode c) x := by
      simp [θ, code, Denumerable.ofNat_encode, hc]
    obtain ⟨s, hs⟩ := (mem_θ_iff _ _ _).mp hy
    refine ⟨s, T x, Option.map_eq_some_iff.mpr ⟨_, hs, LIS.unpack_encode _⟩, ?_⟩
    have htake : (bits B (u x)).take (u x) = bits B (u x) :=
      List.take_of_length_le (by simp)
    apply Bool.eq_iff_iff.mpr
    simp [readTable, T, htake, he]
  · rintro ⟨e, he⟩
    choose s T hs hread using he
    have ht : Computable T := by
      have hp : Partrec (θ e) := Partrec.nat_iff.mpr (exists_code.mpr ⟨code e, rfl⟩)
      refine (hp.map (g := fun _ n => LIS.unpack (A := TruthTable) n)
        (LIS.unpack_pr.to_comp.comp .snd)).of_eq_tot ?_
      intro x
      obtain ⟨y, hy, hyt⟩ := Option.map_eq_some_iff.mp (hs x)
      exact (Part.mem_map_iff _).mpr ⟨y, (mem_θ_iff _ _ _).mpr ⟨s x, hy⟩, hyt⟩
    exact ⟨_, Computable.fst.comp ht, _, (readTable_pr.to_comp.comp
      (ht.comp .fst) .snd).to₂, hread⟩

/-! ## Composition, joins and Schaefer's observation -/

theorem getD_bits (B : Set ℕ) {i n : ℕ} (h : i < n) :
    (bits B n).getD i false = B.boolIndicator i := by
  simp [bits, List.getD, h]

theorem tt_of_manyOne (h : ManyOneReducible (· ∈ A) (· ∈ B)) : A ≤ᵗᵗ B := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨fun x => f x + 1, Primrec.succ.to_comp.comp hf,
    fun x l => l.getD (f x) false, (Primrec.list_getD false).to_comp.comp
      .snd (hf.comp .fst), fun x => ?_⟩
  refine (getD_bits B (Nat.lt_succ_self (f x))).trans ?_
  exact Bool.eq_iff_iff.mpr ((B.mem_iff_boolIndicator _).symm.trans
    ((he x).symm.trans (A.mem_iff_boolIndicator x)))

theorem take_bits (B : Set ℕ) {n m : ℕ} (h : n ≤ m) :
    (bits B m).take n = bits B n := by
  simp [bits, ← List.map_take, min_eq_left h]

private def maximum (l : List ℕ) : ℕ := l.foldr max 0

private theorem maximum_pr : Primrec maximum :=
  Primrec.list_foldr (h := fun _ (p : ℕ × ℕ) => max p.1 p.2) .id (.const 0)
    (Primrec.nat_max.comp (.comp .fst .snd) (.comp .snd .snd))

private theorem le_maximum {i : ℕ} {l : List ℕ} (h : i ∈ l) : i ≤ maximum l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- A bound for all secondary queries, computed before the oracle is read. -/
private theorem combinedUse {u v : ℕ → ℕ} (hu : Computable u) (hv : Computable v) :
    ∃ w, Computable w ∧ ∀ x i, i < u x → v i ≤ w x := by
  refine ⟨_, maximum_pr.to_comp.comp ((LIS.map_computable hv).comp
    (Primrec.list_range.to_comp.comp hu)), fun x i hi => ?_⟩
  exact le_maximum (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem TTReducible.trans (h₁ : A ≤ᵗᵗ B) (h₂ : B ≤ᵗᵗ C) : A ≤ᵗᵗ C := by
  obtain ⟨u, hu, d, hd, he⟩ := h₁
  obtain ⟨v, hv, f, hf, hg⟩ := h₂
  obtain ⟨w, hw, hbound⟩ := combinedUse hu hv
  let read := fun (p : ℕ × List Bool) (i : ℕ) => f i (p.2.take (v i))
  have hr : Computable₂ read := hf.comp .snd
    (Primrec.list_take.to_comp.comp (hv.comp .snd) (.comp .snd .fst))
  have hm := mapWith (Primrec.list_range.to_comp.comp (hu.comp Computable.fst)) hr
  refine ⟨w, hw, _, (hd.comp Computable.fst hm).to₂, fun x => ?_⟩
  refine Eq.trans (congrArg (d x) ?_) (he x)
  apply List.map_congr_left
  intro i hi
  exact (congrArg (f i) (take_bits C (hbound x i (List.mem_range.mp hi)))).trans (hg i)

theorem TTReducible.wtt (h : A ≤ᵗᵗ B) : A ≤ʷᵗᵗ B := by
  obtain ⟨u, hu, d, hd, he⟩ := h
  exact ⟨u, hu, fun x σ => Part.some (d x σ), hd.partrec₂, fun x => by simp [he]⟩

/-- Run the first n partial readers on their designated prefixes of σ, in order. -/
private def reconstruct (v : ℕ → ℕ) (f : ℕ → List Bool →. Bool)
    (σ : List Bool) (n : ℕ) : Part (List Bool) :=
  Nat.rec (Part.some []) (fun i prev => prev.bind fun xs =>
    (f i (σ.take (v i))).map fun b => xs ++ [b]) n

private theorem reconstruct_comp {u v : ℕ → ℕ} {f : ℕ → List Bool →. Bool}
    (hu : Computable u) (hv : Computable v) (hf : Partrec₂ f) :
    Partrec fun p : ℕ × List Bool => reconstruct v f p.2 (u p.1) := by
  let step := fun (p : ℕ × List Bool) (q : ℕ × List Bool) =>
    (f q.1 (p.2.take (v q.1))).map fun b => q.2 ++ [b]
  have hs : Partrec₂ step := by
    have hi : Computable fun p : (ℕ × List Bool) × (ℕ × List Bool) => p.2.1 :=
      .comp .fst .snd
    exact (hf.comp hi (Primrec.list_take.to_comp.comp (hv.comp hi) (.comp .snd .fst))).map
      (Computable.list_concat.comp (.comp .snd (.comp .snd .fst)) .snd)
  exact Partrec.nat_rec (hu.comp .fst) (Computable.const []).partrec hs

theorem WTTReducible.trans (h₁ : A ≤ʷᵗᵗ B) (h₂ : B ≤ʷᵗᵗ C) : A ≤ʷᵗᵗ C := by
  obtain ⟨u, hu, d, hd, he⟩ := h₁
  obtain ⟨v, hv, f, hf, hg⟩ := h₂
  obtain ⟨w, hw, hbound⟩ := combinedUse hu hv
  have hr := (reconstruct_comp hu hv hf).bind
    (g := fun p l => d p.1 l) (hd.comp (.comp .fst .fst) .snd)
  refine ⟨w, hw, _, hr.to₂, fun x => Part.mem_bind_iff.mpr ⟨bits B (u x), ?_, he x⟩⟩
  suffices ∀ n ≤ u x, bits B n ∈ reconstruct v f (bits C (w x)) n from this _ le_rfl
  intro n hn
  induction n with
  | zero => exact Part.mem_some_iff.mpr rfl
  | succ i ih =>
    refine Part.mem_bind_iff.mpr ⟨bits B i, ih (by omega), ?_⟩
    refine Part.mem_map_iff _ |>.mpr ⟨B.boolIndicator i, ?_, ?_⟩
    · rw [take_bits C (hbound x i hn)]
      exact hg i
    · simp [bits, List.range_succ]

theorem WTTReducible.turingLe (h : A ≤ʷᵗᵗ B) : TuringLe A B := by
  obtain ⟨M, hm, _, u, hu, he⟩ := wtt_iff_bounded_machine.mp h
  -- LIS supplies the oracle program returning the encoded prefix.
  have arg := LIS.Oracle.pair (LIS.Oracle.liftComp Computable.id)
    (LIS.Oracle.comp (LIS.Oracle.prefix_recursive (χ B)) (LIS.Oracle.liftComp hu))
  have finish : Partrec (fun z : ℕ => M (z.unpair.1, LIS.unpack z.unpair.2)) :=
    hm.comp (LIS.Code.size_pr.to_comp.pair
      (LIS.unpack_pr.to_comp.comp LIS.Code.bits_pr.to_comp))
  apply RecursiveIn.iff_nat.mpr
  refine ((RecursiveIn.iff_nat.mp finish.recursiveIn).comp arg).of_eq ?_
  intro x
  simp only [LIS.oracle, id_eq, Part.bind_eq_bind, Part.bind_some,
    Nat.unpair_pair, LIS.unpack_encode]
  exact Part.eq_some_iff.mpr (he x)

def join (A B : Set ℕ) : Set ℕ :=
  {n | if n % 2 = 0 then n / 2 ∈ A else n / 2 ∈ B}

theorem tt_join_left (A B : Set ℕ) : A ≤ᵗᵗ join A B := by
  apply tt_of_manyOne
  refine ⟨fun x => 2*x, Primrec.nat_double.to_comp, fun x => ?_⟩
  simp [join]

theorem tt_join_right (A B : Set ℕ) : B ≤ᵗᵗ join A B := by
  apply tt_of_manyOne
  refine ⟨fun x => 2*x+1, Primrec.nat_double_succ.to_comp, fun x => ?_⟩
  simp [join, show (2*x+1) / 2 = x by omega]

theorem join_tt_iff : join A B ≤ᵗᵗ C ↔ A ≤ᵗᵗ C ∧ B ≤ᵗᵗ C := by
  refine ⟨fun h => ⟨(tt_join_left A B).trans h, (tt_join_right A B).trans h⟩, ?_⟩
  rintro ⟨⟨u, hu, d, hd, he⟩, ⟨v, hv, f, hf, hg⟩⟩
  have even : Computable fun n : ℕ => decide (n % 2 = 0) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0)).decide.to_comp
  have half : Computable fun n : ℕ => n / 2 :=
    (Primrec.nat_div.comp .id (.const 2)).to_comp
  refine ⟨_, Computable.cond even (hu.comp half) (hv.comp half), _,
    (Computable.cond (even.comp .fst) (hd.comp (half.comp .fst) .snd)
      (hf.comp (half.comp .fst) .snd)).to₂, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  by_cases hx : x % 2 = 0 <;> simp [hx, he, hg, ← Set.mem_iff_boolIndicator, join]

private theorem asksTrue {d : ℕ → List Bool →. Bool} (hd : Partrec₂ d) :
    ∃ q : ℕ → List Bool → ℕ, Computable₂ q ∧ ∀ x σ, q x σ ∈ K ↔ true ∈ d x σ := by
  let acc := {n : ℕ | true ∈ d n.unpair.1 (LIS.unpack n.unpair.2)}
  have ha : CE acc := by
    have hr := hd.comp LIS.Code.size_pr.to_comp
      (LIS.unpack_pr.to_comp.comp LIS.Code.bits_pr.to_comp)
    let check := fun (_ : ℕ) (b : Bool) => if b then Part.some () else Part.none
    have hp : Partrec₂ check := by
      exact (Partrec.cond Computable.snd (Computable.const ()).partrec Partrec.none).of_eq
        (fun p => by simp [check, Bool.cond_eq_ite])
    refine (hr.bind hp).dom_re.of_eq ?_
    intro n
    simp [acc, check, LIS.Code.size, LIS.Code.bits, Part.dom_iff_mem, Part.mem_bind_iff]
  obtain ⟨f, hf, he⟩ := manyOne_K_of_ce ha
  refine ⟨fun x σ => f (Nat.pair x (encode σ)),
    hf.comp (Primrec₂.natPair.to_comp.comp .fst (Computable.encode.comp .snd)), ?_⟩
  intro x σ
  simpa [acc, Nat.unpair_pair] using (he (Nat.pair x (encode σ))).symm

/-- Ask K whether the partial decoder returns true on each possible prefix.
All those questions can be prepared before reading a single bit of B. -/
theorem WTTReducible.tt_join_K (h : A ≤ʷᵗᵗ B) : A ≤ᵗᵗ join B K := by
  obtain ⟨u, hu, d, hd, he⟩ := h
  obtain ⟨q, hq, hq'⟩ := asksTrue hd
  -- Bound every possible odd query before reading even positions.
  let uses := fun x => (binaryWords (u x)).map fun σ => 2 * q x σ + 2
  have uses_comp : Computable uses :=
    mapWith (binaryWords_pr.to_comp.comp hu)
      (Primrec.succ.to_comp.comp (Primrec.nat_double_succ.to_comp.comp hq))
  let w := fun x => max (2 * u x) (maximum (uses x))
  have hw : Computable w := Primrec.nat_max.to_comp.comp
    (Primrec.nat_double.to_comp.comp hu) (maximum_pr.to_comp.comp uses_comp)
  let evens := fun (p : ℕ × List Bool) =>
    (List.range (u p.1)).map (fun i => p.2.getD (2*i) false)
  have hm : Computable evens :=
    mapWith (Primrec.list_range.to_comp.comp (hu.comp .fst))
      ((Primrec.list_getD false).to_comp.comp (.comp .snd .fst)
        (Primrec.nat_double.to_comp.comp .snd))
  refine ⟨w, hw, fun x σ => σ.getD (2 * q x (evens (x, σ)) + 1) false,
    (Primrec.list_getD false).to_comp.comp .snd
      (Primrec.nat_double_succ.to_comp.comp (hq.comp .fst hm)), ?_⟩
  intro x
  have hev : evens (x, bits (join B K) (w x)) = bits B (u x) := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < u x := List.mem_range.mp hi
    have hiw : 2*i < w x := lt_of_lt_of_le (by omega) (le_max_left (2*u x) _)
    refine (getD_bits _ hiw).trans (Bool.eq_iff_iff.mpr ?_)
    simp [← Set.mem_iff_boolIndicator, join]
  let k := q x (bits B (u x))
  have hk : 2*k+2 ∈ uses x := List.mem_map.mpr ⟨bits B (u x), by simp, rfl⟩
  have hl : 2*k+1 < w x := le_trans (le_maximum hk) (le_max_right _ _)
  dsimp only
  rw [hev, getD_bits _ hl]
  apply Bool.eq_iff_iff.mpr
  have hodd : 2*k+1 ∈ join B K ↔ k ∈ K := by
    simp [join, show (2*k+1)/2 = k by omega]
  rw [← Set.mem_iff_boolIndicator, hodd]
  exact (hq' x _).trans (by rw [Part.eq_some_iff.mpr (he x), Part.mem_some_iff, eq_comm])

/-- Schaefer, A guided tour of minimal indices and shortest descriptions, §4. -/
theorem tt_of_wtt_of_K_tt (h : A ≤ʷᵗᵗ B) (hK : K ≤ᵗᵗ B) : A ≤ᵗᵗ B := by
  exact h.tt_join_K.trans (join_tt_iff.mpr
    ⟨tt_of_manyOne (manyOneReducible_refl (· ∈ B)), hK⟩)

theorem K'_tt_iff : K' ≤ᵗᵗ B ↔ K ≤ᵗᵗ B ∧ K' ≤ʷᵗᵗ B := by
  exact ⟨fun h => ⟨(tt_of_manyOne (manyOne_jump K)).trans h, h.wtt⟩,
    fun h => tt_of_wtt_of_K_tt h.2 h.1⟩

end MinimalIndices
