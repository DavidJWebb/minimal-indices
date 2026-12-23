module
public import MinimalIndices.Enumeration
public import MinimalIndices.Ramsey
public import MinimalIndices.Lists
public import Mathlib.Data.Finset.Dedup

/-! # Effective search for a largest homogeneous set

Lists carry the algorithms. Finsets appear only in the specifications.
The search may receive duplicate endpoints, and the coloring need not
be primitive recursive or have a supplied bound.
-/

@[expose] public section
namespace MinimalIndices

namespace Coloring

def adjoin (x : ℕ) (l : List ℕ) : List ℕ :=
  if x ∈ l then l else x :: l

private theorem adjoin_pr : Primrec₂ adjoin :=
  Primrec.ite (Enumeration.mem_pr.comp .fst .snd) .snd (Primrec.list_cons.comp .fst .snd)

def subsets (l : List ℕ) : List (List ℕ) :=
  l.foldr (fun x r => r ++ r.map (adjoin x)) [[]]

private theorem subsets_pr : Primrec subsets :=
  Primrec.list_foldr (h := fun _ (p : ℕ × List (List ℕ)) => p.2 ++ p.2.map (adjoin p.1))
    .id (.const [[]]) (Primrec.list_append.comp (.comp .snd .snd)
      (Primrec.list_map (.comp .snd .snd) (adjoin_pr.comp (.comp .fst (.comp .snd .fst)) .snd)))

private theorem mem_subsets {l t : List ℕ} (ht : t ∈ subsets l) :
    t.Nodup ∧ t.toFinset ⊆ l.toFinset := by
  induction l generalizing t with
  | nil =>
    have : t = [] := by simpa [subsets] using ht
    simp [this]
  | cons x l ih =>
    change t ∈ subsets l ++ (subsets l).map (adjoin x) at ht
    rw [List.toFinset_cons]
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨(ih ht).1, (ih ht).2.trans (Finset.subset_insert _ _)⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hd, hs⟩ := ih hu
    unfold adjoin
    split
    · exact ⟨hd, hs.trans (Finset.subset_insert _ _)⟩
    · exact ⟨List.nodup_cons.mpr ⟨by assumption, hd⟩, by
        rw [List.toFinset_cons]
        exact Finset.insert_subset_insert x hs⟩

private theorem exists_subset {l : List ℕ} {U : Finset ℕ} (h : U ⊆ l.toFinset) :
    ∃ t ∈ subsets l, t.toFinset = U := by
  induction l generalizing U with
  | nil =>
    have : U = ∅ := by simpa using h
    exact ⟨[], by simp [subsets], by simp [this]⟩
  | cons x l ih =>
    have hs : U.erase x ⊆ l.toFinset := by
      intro y hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
      exact List.mem_toFinset.mpr ((List.mem_cons.mp
        (List.mem_toFinset.mp (h hmem))).resolve_left hne)
    obtain ⟨t, ht, he⟩ := ih hs
    change ∃ a ∈ subsets l ++ (subsets l).map (adjoin x), a.toFinset = U
    by_cases hx : x ∈ U
    · have hn : x ∉ t := by simp [← List.mem_toFinset, he]
      refine ⟨adjoin x t, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t, ht, rfl⟩)), ?_⟩
      rw [adjoin, ite_eq_right hn, List.toFinset_cons, he, Finset.insert_erase hx]
    · exact ⟨t, List.mem_append.mpr (.inl ht), he.trans (Finset.erase_eq_of_notMem hx)⟩

def longer (l r : List ℕ) := if r.length ≤ l.length then l else r

def best (ls : List (List ℕ)) := ls.foldr longer []

private theorem best_pr : Primrec best :=
  Primrec.list_foldr (h := fun _ (p : List ℕ × List ℕ) => longer p.1 p.2)
    .id (.const []) (Primrec.ite
      (Primrec.nat_le.comp (Primrec.list_length.comp (.comp .snd .snd))
        (Primrec.list_length.comp (.comp .fst .snd))) (.comp .fst .snd) (.comp .snd .snd))

private theorem best_spec (ls : List (List ℕ)) :
    (best ls = [] ∨ best ls ∈ ls) ∧ ∀ t ∈ ls, t.length ≤ (best ls).length := by
  induction ls with
  | nil => simp [best]
  | cons l ls ih =>
    change (longer l (best ls) = [] ∨ longer l (best ls) ∈ l :: ls) ∧ _
    change _ ∧ ∀ t ∈ l :: ls, t.length ≤ (longer l (best ls)).length
    unfold longer
    split
    · rename_i h
      exact ⟨.inr (by simp), fun t ht => (List.mem_cons.mp ht).elim
        (fun e => by simp [e]) (fun hm => (ih.2 t hm).trans h)⟩
    · rename_i h
      exact ⟨ih.1.imp_right (List.mem_cons_of_mem _), fun t ht =>
        (List.mem_cons.mp ht).elim (fun e => e.symm ▸ le_of_not_ge h) (ih.2 t)⟩

def pairs (l : List ℕ) : List (ℕ × ℕ) :=
  (l.flatMap fun i => l.map (Prod.mk i)).filter (fun p => decide (p.1 < p.2))

private theorem pairs_pr : Primrec pairs := by
  have h : Primrec fun l : List ℕ => l.flatMap fun i => l.map (Prod.mk i) :=
    Primrec.list_flatMap .id (Primrec.list_map .fst ((Primrec.snd.comp .fst).pair .snd))
  exact (Primrec.listFilter (Primrec.nat_lt.comp Primrec.fst Primrec.snd)).comp h

def constantColor (l : List ℕ) : Bool :=
  l.all fun y => y == l.getD 0 0

private theorem constantColor_pr : Primrec constantColor :=
  Primrec.list_all .id (Primrec.beq.comp .snd ((Primrec.list_getD 0).comp .fst (.const 0)))

private theorem constantColor_iff (l : List ℕ) :
    constantColor l ↔ ∃ c, ∀ x ∈ l, x = c := by
  cases l with
  | nil => exact ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩
  | cons x xs =>
    simp only [constantColor, List.all_eq_true, beq_iff_eq]
    refine ⟨fun h => ⟨_, h⟩, ?_⟩
    rintro ⟨c, hc⟩ y hy
    exact (hc y hy).trans (hc x (by simp)).symm

def good (f : ℕ → ℕ → ℕ) (l : List ℕ) : Bool :=
  constantColor ((pairs l).map (fun p => f p.1 p.2))

private theorem good_iff (f : ℕ → ℕ → ℕ) (l : List ℕ) :
    good f l ↔ HomogeneousPairs f l.toFinset := by
  rw [good, constantColor_iff]
  apply exists_congr
  intro c
  simp [pairs]
  grind

/-- Choose an actual list so it can serve as the state of a later computation. -/
def largest (S : List ℕ) (f : ℕ → ℕ → ℕ) : List ℕ :=
  best ((subsets S).filter (good f))

theorem largest_spec (S : List ℕ) (f : ℕ → ℕ → ℕ) :
    (largest S f).Nodup ∧ (largest S f).toFinset ⊆ S.toFinset ∧
      HomogeneousPairs f (largest S f).toFinset ∧
      ∀ U : Finset ℕ, U ⊆ S.toFinset → HomogeneousPairs f U →
        U.card ≤ (largest S f).length := by
  unfold largest
  obtain ⟨hbest, hlen⟩ := best_spec ((subsets S).filter (good f))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hbest with h | h
    · simp [h]
    · exact (mem_subsets (List.mem_filter.mp h).1).1
  · rcases hbest with h | h
    · simp [h]
    · exact (mem_subsets (List.mem_filter.mp h).1).2
  · rcases hbest with h | h
    · exact ⟨0, by simp [h]⟩
    · exact (good_iff _ _).mp (List.mem_filter.mp h).2
  · intro U hu hh
    obtain ⟨t, ht, rfl⟩ := exists_subset hu
    rw [List.toFinset_card_of_nodup (mem_subsets ht).1]
    exact hlen t (List.mem_filter.mpr ⟨ht, (good_iff _ _).mpr hh⟩)

/-- The order is inherited from the available list. Thus an interval stored
in decreasing order remains in decreasing order when it is thinned. -/
theorem largest_sublist (S : List ℕ) (f : ℕ → ℕ → ℕ) : List.Sublist (largest S f) S := by
  have sub {l t : List ℕ} (ht : t ∈ subsets l) : List.Sublist t l := by
    induction l generalizing t with
    | nil =>
      have : t = [] := by simpa [subsets] using ht
      simp [this]
    | cons x l ih =>
      change t ∈ subsets l ++ (subsets l).map (adjoin x) at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact (ih ht).cons x
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      unfold adjoin
      split
      · exact (ih hu).cons x
      · exact (ih hu).cons_cons x
  unfold largest
  rcases (best_spec ((subsets S).filter (good f))).1 with h | h
  · simp [h]
  exact sub (List.mem_filter.mp h).1

theorem filter_pr {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => (l a).filter (f a) := by
  have hg : Primrec₂ (fun a => Option.guard (fun x => f a x)) := by
    refine (Primrec.cond hf (Primrec.option_some.comp .snd) (.const none)).of_eq ?_
    intro v
    simp [Option.guard, Bool.cond_eq_ite]
  exact (Primrec.listFilterMap hl hg).of_eq fun a => by simp [List.filterMap_eq_filter]

theorem largest_pr {α : Type} [Primcodable α] {S : α → List ℕ} {f : α → ℕ → ℕ → ℕ}
    (hS : Primrec S) (hf : Primrec (fun t : α × ℕ × ℕ => f t.1 t.2.1 t.2.2)) :
    Primrec fun a => largest (S a) (f a) := by
  have hg : Primrec₂ (fun a l => good (f a) l) := by
    have hp : Primrec (fun v : α × List ℕ => pairs v.2) := pairs_pr.comp .snd
    have hc : Primrec₂ (fun (v : α × List ℕ) (q : ℕ × ℕ) => f v.1 q.1 q.2) :=
      hf.comp ((Primrec.fst.comp .fst).pair .snd)
    exact constantColor_pr.comp (Primrec.list_map hp hc)
  exact best_pr.comp (filter_pr (subsets_pr.comp hS) hg)

end Coloring

open Coloring

/-- The parameter p encodes the input table and the available endpoints.
Use lists for computation and finite sets for the specification. -/
theorem computable_largest_homogeneous
    {S : ℕ → List ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable S)
    (hf : Computable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2)) :
    ∃ H : ℕ → List ℕ, Computable H ∧ ∀ p,
      (H p).Nodup ∧ (H p).toFinset ⊆ (S p).toFinset ∧
      HomogeneousPairs (f p) (H p).toFinset ∧
      ∀ U : Finset ℕ, U ⊆ (S p).toFinset → HomogeneousPairs (f p) U →
        U.card ≤ (H p).length := by
  have hg : Computable₂ (fun p l => good (f p) l) := by
    have hp : Computable (fun a : ℕ × List ℕ => pairs a.2) := pairs_pr.to_comp.comp .snd
    have hc : Computable₂ (fun (a : ℕ × List ℕ) (q : ℕ × ℕ) => f a.1 q.1 q.2) :=
      hf.comp ((Computable.fst.comp .fst).pair .snd)
    exact constantColor_pr.to_comp.comp (mapWith hp hc)
  exact ⟨fun p => largest (S p) (f p),
    best_pr.to_comp.comp (filterWith (subsets_pr.to_comp.comp hS) hg),
    fun p => largest_spec _ _⟩

end MinimalIndices
