module
public import LatticeInitialSegments.Projection

/-! # Uniform computable maps and filters on lists -/

@[expose] public section
namespace MinimalIndices

/-- Map a computable function with an extra input parameter over a list.
Pair each item with the parameter to use the unary list map from LIS. -/
theorem mapWith {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Inhabited α] [Inhabited β] {l : α → List β} {f : α → β → γ}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable fun a => (l a).map (f a) := by
  have tag : Primrec₂ (fun (a : α) (xs : List β) => xs.map (Prod.mk a)) :=
    Primrec.list_map .snd ((Primrec.fst.comp .fst).pair .snd)
  have hm := LIS.map_computable (f := fun p : α × β => f p.1 p.2) hf
  exact (hm.comp (tag.to_comp.comp .id hl)).of_eq fun a => by simp [Function.comp_def]

theorem filterWith {α β : Type} [Primcodable α] [Primcodable β]
    [Inhabited α] [Inhabited β] {l : α → List β} {f : α → β → Bool}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable fun a => (l a).filter (f a) := by
  have h : Computable₂ (fun a => Option.guard (fun x => f a x)) := by
    refine (Computable.cond hf (Computable.option_some.comp .snd) (.const none)).of_eq ?_
    intro p
    simp [Option.guard, Bool.cond_eq_ite]
  have collect : Primrec (fun xs : List (Option β) => xs.filterMap id) :=
    Primrec.listFilterMap .id .snd
  refine (collect.to_comp.comp (mapWith hl h)).of_eq ?_
  intro a
  simp only [List.filterMap_map, Function.id_comp, List.filterMap_eq_filter]

end MinimalIndices
