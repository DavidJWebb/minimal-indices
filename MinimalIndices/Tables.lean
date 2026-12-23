module
public import MinimalIndices.Triples

/-! # Finite tables with several output bits

The rows of a table are stored in the order given by binaryWords. Counting
the rows suffices to find an omitted vector. The larger, doubly exponential
palette is used only for the Ramsey estimate. -/

@[expose] public section
namespace MinimalIndices

@[simp] theorem length_binaryWords (n : ℕ) : (binaryWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binaryWords, ih, pow_succ, Nat.mul_two]

theorem nodup_binaryWords (n : ℕ) : (binaryWords n).Nodup := by
  induction n with
  | zero => simp [binaryWords]
  | succ n ih =>
    rw [binaryWords, List.nodup_append]
    refine ⟨ih.map (by simp [Function.Injective]), ih.map (by simp [Function.Injective]), ?_⟩
    simp

abbrev Rows := List (List Bool)

namespace Rows

def Sized (p q : ℕ) (F : Rows) : Prop :=
  F.length = 2^p ∧ ∀ τ ∈ F, τ.length = q

def tabulate (p : ℕ) (f : List Bool → List Bool) : Rows := (binaryWords p).map f

def eval (F : Rows) (σ : List Bool) : List Bool :=
  F.getD ((binaryWords σ.length).idxOf σ) []

theorem idx_pr : Primrec₂ (fun (xs : Rows) (σ : List Bool) => xs.idxOf σ) := by
  refine (Primrec.list_idxOf.comp Primrec.snd Primrec.fst).to₂.of_eq ?_
  intro xs σ
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.idxOf_cons, beq_iff_eq]
    simpa using congrArg (fun i => if x = σ then 0 else i+1) ih

theorem eval_pr : Primrec₂ eval :=
  (Primrec.list_getD []).comp .fst (idx_pr.comp
    (binaryWords_pr.comp (Primrec.list_length.comp .snd)) .snd)

variable {p q : ℕ} {F : Rows} {σ : List Bool}

theorem sized_tabulate {f : List Bool → List Bool}
    (hf : ∀ σ : List Bool, σ.length = p → (f σ).length = q) :
    Sized p q (tabulate p f) := by
  simpa [Sized, tabulate] using hf

theorem eval_tabulate (f : List Bool → List Bool) (hσ : σ.length = p) :
    eval (tabulate p f) σ = f σ := by
  rw [eval, hσ, tabulate, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_idxOf (mem_binaryWords.mpr hσ)]
  rfl

theorem eval_mem (hlen : F.length = 2^p) (hσ : σ.length = p) : eval F σ ∈ F := by
  have hi := List.idxOf_lt_length_iff.mpr (mem_binaryWords.mpr hσ)
  have hj : (binaryWords p).idxOf σ < F.length := by
    rwa [hlen, ← length_binaryWords]
  rw [eval, hσ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem _

theorem Sized.length_eval (hF : Sized p q F) (hσ : σ.length = p) : (eval F σ).length = q :=
  hF.2 _ (eval_mem hF.1 hσ)

/-- Find the first absent row by finite search. -/
def omitted (p : ℕ) (F : Rows) : List Bool :=
  ((binaryWords (p+1)).filter (fun τ => decide (F.idxOf τ = F.length))).getD 0 []

theorem omitted_pr : Primrec₂ omitted := by
  have hm : Primrec₂ (fun v : ℕ × Rows => fun τ : List Bool =>
      decide (v.2.idxOf τ = v.2.length)) :=
    (Primrec.eq.comp (idx_pr.comp (.comp .snd .fst) .snd)
      (Primrec.list_length.comp (.comp .snd .fst))).decide
  exact (Primrec.list_getD []).comp (Coloring.filter_pr
    (binaryWords_pr.comp (Primrec.succ.comp .fst)) hm) (.const 0)

theorem omitted_spec (hlen : F.length ≤ 2^p) :
    (omitted p F).length = p+1 ∧ omitted p F ∉ F := by
  let L := (binaryWords (p+1)).filter (fun τ => decide (F.idxOf τ = F.length))
  have mem (τ) : τ ∈ L ↔ τ.length = p+1 ∧ τ ∉ F := by
    simp [L, List.idxOf_eq_length_iff]
  have hne : L ≠ [] := by
    intro hempty
    have hsub : (binaryWords (p+1)).toFinset ⊆ F.toFinset := by
      intro τ hτ
      rw [List.mem_toFinset, mem_binaryWords] at hτ
      rw [List.mem_toFinset]
      by_contra hn
      have := (mem τ).mpr ⟨hτ, hn⟩
      simp [hempty] at this
    have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le (l := F))
    rw [List.toFinset_card_of_nodup (nodup_binaryWords _), length_binaryWords, pow_succ] at hc
    have : 0 < 2^p := Nat.two_pow_pos p
    omega
  apply (mem _).mp
  change L.getD 0 [] ∈ L
  cases he : L with
  | nil => exact (hne he).elim
  | cons a as => exact List.mem_cons_self ..

/-- Extend a prefix to u bits by putting 1 exactly on [i,j) above p. -/
def extend (p u i j : ℕ) (σ : List Bool) : List Bool :=
  (List.range u).map fun x =>
    if x < p then σ.getD x false else decide (i ≤ x) && decide (x < j)

@[simp] theorem length_extend (p u i j : ℕ) (σ : List Bool) :
    (extend p u i j σ).length = u := by simp [extend]

theorem extend_bits {B : Set ℕ} {u i j : ℕ} (h : Block B p u i j) :
    extend p u i j (bits B p) = bits B u := by
  apply List.map_congr_left
  intro x hx
  split
  · exact getD_bits B (by assumption)
  · rename_i hge
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      ← Set.mem_iff_boolIndicator]
    exact (h x (le_of_not_gt hge) (List.mem_range.mp hx)).symm

/-- Store all outputs of the induced table, including those on prefixes
which will never occur during the construction. -/
def induced (p u : ℕ) (F : Rows) (i j : ℕ) : Rows :=
  tabulate p fun σ => eval F (extend p u i j σ)

theorem induced_pr {α : Type} [Primcodable α] {l u i j : α → ℕ} {f : α → Rows}
    (hl : Primrec l) (hu : Primrec u) (hf : Primrec f) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => induced (l a) (u a) (f a) (i a) (j a)) := by
  have he : Primrec₂ (fun a σ => extend (l a) (u a) (i a) (j a) σ) := by
    refine Primrec.list_map (Primrec.list_range.comp (hu.comp .fst)) ?_
    exact Primrec.ite (Primrec.nat_lt.comp .snd (hl.comp (.comp .fst .fst)))
      ((Primrec.list_getD false).comp (.comp .snd .fst) .snd)
      (Primrec.and.comp (Primrec.nat_le.comp (hi.comp (.comp .fst .fst)) .snd).decide
        (Primrec.nat_lt.comp .snd (hj.comp (.comp .fst .fst))).decide)
  exact Primrec.list_map (binaryWords_pr.comp hl) (eval_pr.comp (hf.comp .fst) he)

variable {u i j : ℕ}

theorem Sized.induced (hF : Sized u q F) (p i j : ℕ) :
    Sized p q (Rows.induced p u F i j) :=
  sized_tabulate fun _ _ => hF.length_eval (length_extend ..)

theorem eval_induced {B : Set ℕ} (h : Block B p u i j) :
    eval (induced p u F i j) (bits B p) = eval F (bits B u) := by
  rw [induced, eval_tabulate _ (length_bits ..), extend_bits h]

/-- This enumeration is used only in the cardinality argument. -/
private def palette (q : ℕ) : ℕ → List Rows
  | 0 => [[]]
  | n+1 => (binaryWords q).flatMap fun τ => (palette q n).map (τ :: ·)

private theorem palette_length (q n : ℕ) : (palette q n).length = 2^(q*n) := by
  induction n with
  | zero => simp [palette]
  | succ n ih =>
    simp [palette, List.length_flatMap, ih, List.map_const', List.sum_replicate,
      Nat.mul_succ, pow_add, Nat.mul_comm]

private theorem palette_mem (h : ∀ τ ∈ F, τ.length = q) : F ∈ palette q F.length := by
  induction F with
  | nil => simp [palette]
  | cons τ F ih =>
    rw [List.length_cons, palette]
    exact List.mem_flatMap.mpr ⟨τ, mem_binaryWords.mpr (h τ (by simp)),
      List.mem_map.mpr ⟨F, ih (fun ρ hρ => h ρ (List.mem_cons_of_mem _ hρ)), rfl⟩⟩

def colors (p q : ℕ) : ℕ := 2^(q*2^p)
def bound (p q k : ℕ) : ℕ := ramseyBound (colors p q) k

/-- The natural codes of the tables need not be below C. Temporarily
replace each table by its position in the palette to apply finite Ramsey. -/
theorem homogeneous_exists {S : Finset ℕ} {k : ℕ} (hF : Sized u q F)
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hs : bound p q k ≤ S.card) :
    ∃ H ⊆ S, k ≤ H.card ∧ HomogeneousPairs
      (fun i j => Encodable.encode (induced p u F i j)) H := by
  let P := palette q (2^p)
  let f := fun i j => induced p u F i j
  have hm (i j) : f i j ∈ P := by
    have hh := hF.induced p i j
    have he := palette_mem hh.2
    rw [hh.1] at he
    exact he
  have hc : 2 ≤ colors p q := by
    have hpos : 0 < q * 2^p := Nat.mul_pos hq (Nat.two_pow_pos p)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ q * 2^p from hpos)
  have hb (i j) : P.idxOf (f i j) < colors p q := by
    rw [colors, ← palette_length]
    exact List.idxOf_lt_length_iff.mpr (hm i j)
  obtain ⟨H, hsub, hlen, c, h⟩ := finite_ramsey_pairs hc hk S
    (fun i j => P.idxOf (f i j)) (fun i _ j _ _ => hb i j) hs
  refine ⟨H, hsub, hlen, Encodable.encode (P.getD c []), fun i hi j hj hij => ?_⟩
  rw [← h i hi j hj hij, List.getD_eq_getElem?_getD, List.getElem?_idxOf (hm i j)]
  rfl

/-- Keep a largest homogeneous subset, retaining the input order. -/
def thin (p u : ℕ) (F : Rows) (S : List ℕ) : List ℕ :=
  Coloring.largest S (fun i j => Encodable.encode (induced p u F i j))

/-- Any increasing pair from H gives the common table. For fewer than two
vertices this choice is immaterial, and the table still has the right size. -/
def common (p u : ℕ) (F : Rows) (H : List ℕ) : Rows :=
  induced p u F (min (H.getD 0 0) (H.getD 1 0)) (max (H.getD 0 0) (H.getD 1 0))

section Uniform
variable {α : Type} [Primcodable α] {l r : α → ℕ} {f : α → Rows} {s : α → List ℕ}

theorem thin_pr (hl : Primrec l) (hr : Primrec r) (hf : Primrec f) (hs : Primrec s) :
    Primrec fun v => thin (l v) (r v) (f v) (s v) := by
  apply Coloring.largest_pr hs
  exact Primrec.encode.comp (induced_pr (hl.comp .fst) (hr.comp .fst) (hf.comp .fst)
    (.comp .fst .snd) (.comp .snd .snd))

theorem common_pr (hl : Primrec l) (hr : Primrec r) (hf : Primrec f) (hs : Primrec s) :
    Primrec fun v => common (l v) (r v) (f v) (s v) := by
  have hx := (Primrec.list_getD 0).comp hs (Primrec.const 0)
  have hy := (Primrec.list_getD 0).comp hs (Primrec.const 1)
  exact induced_pr hl hr hf (Primrec.nat_min.comp hx hy) (Primrec.nat_max.comp hx hy)

end Uniform

variable {S : List ℕ}

theorem thin_sublist (p u : ℕ) (F : Rows) (S : List ℕ) :
    List.Sublist (thin p u F S) S := Coloring.largest_sublist _ _

theorem thin_nodup (p u : ℕ) (F : Rows) (S : List ℕ) :
    (thin p u F S).Nodup := (Coloring.largest_spec _ _).1

theorem thin_length {k : ℕ} (hF : Sized u q F) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hs : bound p q k ≤ S.toFinset.card) : k ≤ (thin p u F S).length := by
  obtain ⟨H, hsub, hlen, hh⟩ := homogeneous_exists hF hq hk hs
  exact hlen.trans ((Coloring.largest_spec S _).2.2.2 H hsub hh)

theorem Sized.common (hF : Sized u q F) (p : ℕ) (H : List ℕ) :
    Sized p q (Rows.common p u F H) := hF.induced ..

theorem induced_eq_common (hi : i ∈ thin p u F S) (hj : j ∈ thin p u F S) (hij : i < j) :
    induced p u F i j = common p u F (thin p u F S) := by
  let f := fun i j => Encodable.encode (induced p u F i j)
  obtain ⟨c, hc⟩ : HomogeneousPairs f (thin p u F S).toFinset :=
    (Coloring.largest_spec _ _).2.2.1
  have hn := thin_nodup p u F S
  have he := hc i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj) hij
  apply Encodable.encode_injective
  refine he.trans ?_
  generalize thin p u F S = H at *
  match H with
  | [] => simp at hi
  | [x] => simp at hi hj; omega
  | x :: y :: xs =>
    have hxy : x ≠ y := by
      intro h
      simp [h] at hn
    change c = f (min x y) (max x y)
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact (hc x (by simp) y (by simp) h).symm
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact (hc y (by simp) x (by simp) h).symm

/-- Lemma 3.2 in terms of its two effective outputs. -/
theorem coloring {k : ℕ} (hF : Sized u q F) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hs : bound p q k ≤ S.toFinset.card) :
    let H := thin p u F S
    let G := common p u F H
    List.Sublist H S ∧ H.Nodup ∧ k ≤ H.length ∧ Sized p q G ∧
      ∀ i ∈ H, ∀ j ∈ H, i < j → ∀ σ : List Bool, σ.length = p →
        eval F (extend p u i j σ) = eval G σ := by
  refine ⟨thin_sublist .., thin_nodup .., thin_length hF hq hk hs,
    hF.common .., fun i hi j hj hij σ hσ => ?_⟩
  rw [← induced_eq_common hi hj hij, induced, eval_tabulate _ hσ]

end Rows
end MinimalIndices
