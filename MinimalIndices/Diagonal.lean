module
public import MinimalIndices.Action
public import MinimalIndices.Recovery

/-! # Waiting for a finite batch of tables and diagonalizing

For a total producer, the batch on X_e is eventually ready. Acting only
at the first such stage fixes D on that entire batch once and for all.
The proof applies uniformly to every oracle respecting the retained sets. -/

@[expose] public section
namespace MinimalIndices

namespace Action

def inputs (e : ℕ) : List ℕ :=
  (List.range (endpoint e + 1)).map (Nat.pair e)

theorem inputs_pr : Primrec inputs :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp endpoint_pr))
    (Primrec₂.natPair.comp .fst .snd)

theorem inputs_disjoint {e f : ℕ} (h : e ≠ f) : List.Disjoint (inputs e) (inputs f) := by
  rw [List.disjoint_left]
  rintro x hx hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, he⟩ := List.mem_map.mp hy
  exact h (Nat.pair_eq_pair.mp he).1.symm

def fits (u : ℕ) (o : Option TruthTable) : Bool :=
  (o.map fun T => decide (T.1 ≤ u)).getD false

def ready (e s : ℕ) : Bool :=
  decide (e ≤ s) && (inputs e).all fun x => fits (endpoint (s+1)) (tableAt e s x)

def acts (e s : ℕ) : Bool :=
  ready e s && (List.range s).all (fun t => !(ready e t))

theorem fits_pr : Primrec₂ fits :=
  Primrec.option_getD.comp (Primrec.option_map .snd
    (Primrec.nat_le.comp (.comp .fst .snd) (.comp .fst .fst)).decide) (.const false)

theorem ready_pr : Primrec₂ ready := by
  have ht : Primrec₂ (fun v : ℕ × ℕ => fun x => tableAt v.1 v.2 x) :=
    tableAt_primrec.comp ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd))
  exact Primrec.and.comp (Primrec.nat_le.comp .fst .snd).decide
    (Primrec.list_all (inputs_pr.comp .fst) (fits_pr.comp
      (endpoint_pr.comp (Primrec.succ.comp (.comp .snd .fst))) ht))

theorem acts_pr : Primrec₂ acts :=
  Primrec.and.comp ready_pr (Primrec.list_all (Primrec.list_range.comp .snd)
    (Primrec.not.comp (ready_pr.comp (.comp .fst .fst) .snd)))

variable {e s t : ℕ}

theorem ready_iff : ready e s ↔ e ≤ s ∧ ∀ x ∈ inputs e,
    ∃ T, tableAt e s x = some T ∧ T.1 ≤ endpoint (s+1) := by
  have h (x : ℕ) : fits (endpoint (s+1)) (tableAt e s x) ↔
      ∃ T, tableAt e s x = some T ∧ T.1 ≤ endpoint (s+1) := by
    cases tableAt e s x <;> simp [fits]
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, h]

theorem acts_iff : acts e s ↔ ready e s ∧ ∀ t < s, ¬ready e t := by
  simp [acts, List.all_eq_true]

theorem acts_unique (hs : acts e s) (ht : acts e t) : s = t :=
  le_antisymm (le_of_not_gt fun h => (acts_iff.mp hs).2 t h (acts_iff.mp ht).1)
    (le_of_not_gt fun h => (acts_iff.mp ht).2 s h (acts_iff.mp hs).1)

/-- Even if the producer is slow or has very large uses, one stage suffices
for these finitely many inputs. No bound on that stage is assumed. -/
theorem acts_of_total (h : ∀ x, ∃ s T, tableAt e s x = some T) : ∃ s, acts e s := by
  have batch (xs : List ℕ) : ∃ s, e ≤ s ∧ ∀ x ∈ xs,
      ∃ T, tableAt e s x = some T ∧ T.1 ≤ endpoint (s+1) := by
    induction xs with
    | nil => exact ⟨e, le_rfl, by simp⟩
    | cons x xs ih =>
      obtain ⟨s, hs, hb⟩ := ih
      obtain ⟨t, T, ht⟩ := h x
      let u := max s (max t T.1)
      have hu : s ≤ u := le_max_left _ _
      refine ⟨u, hs.trans hu, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · have := le_endpoint (u+1)
        exact ⟨T, tableAt_mono (by unfold u; omega) ht, by omega⟩
      obtain ⟨U, hU, huse⟩ := hb y hy
      exact ⟨U, tableAt_mono hu hU, huse.trans (endpoint_strict.monotone (by omega))⟩
  obtain ⟨s, hs⟩ := batch (inputs e)
  have hex : ∃ s, ready e s := ⟨s, ready_iff.mpr hs⟩
  exact ⟨Nat.find hex, acts_iff.mpr ⟨Nat.find_spec hex, fun _ => Nat.find_min hex⟩⟩

def answer (e s x : ℕ) (σ : List Bool) : Bool :=
  readTable ((tableAt e s x).getD (0, [])) σ

def joint (e s : ℕ) : Rows :=
  Rows.tabulate (endpoint (s+1)) fun σ => (inputs e).map fun x => answer e s x σ

theorem joint_pr : Primrec₂ joint := by
  have ht : Primrec (fun z : ((ℕ × ℕ) × List Bool) × ℕ =>
      tableAt z.1.1.1 z.1.1.2 z.2) :=
    tableAt_primrec.comp ((Primrec.fst.comp (.comp .fst .fst)).pair
      ((Primrec.snd.comp (.comp .fst .fst)).pair .snd))
  exact Primrec.list_map (binaryWords_pr.comp (endpoint_pr.comp (Primrec.succ.comp .snd)))
    (Primrec.list_map (inputs_pr.comp (.comp .fst .fst))
      (readTable_pr.comp (Primrec.option_getD.comp ht (.const (0, []))) (.comp .snd .fst)))

theorem joint_sized (e s : ℕ) : Rows.Sized (endpoint (s+1)) (endpoint e + 1) (joint e s) :=
  Rows.sized_tabulate fun _ _ => by simp [inputs]

def run (e s : ℕ) (S : Pools) := pass e (s+1-e) S (joint e s)

theorem run_pr {α : Type} [Primcodable α] {i t : α → ℕ} {P : α → Pools}
    (hi : Primrec i) (ht : Primrec t) (hp : Primrec P) :
    Primrec fun a => run (i a) (t a) (P a) :=
  pass_pr hi (Primrec.nat_sub.comp (Primrec.succ.comp ht) hi) hp (joint_pr.comp hi ht)

theorem run_spec (hs : acts e s) (S : Pools) : Spec e e (s+1-e) S (joint e s) (run e s S) := by
  have he := (ready_iff.mp (acts_iff.mp hs).1).1
  apply pass_spec le_rfl
  rw [show e+(s+1-e) = s+1 by omega]
  exact joint_sized e s

/-- P e s is the list of pools immediately before R_e is considered at stage s. -/
abbrev Before := ℕ → ℕ → Pools

def chosen (P : Before) (e s : ℕ) : List Bool := vector e (run e s (P e s))

def D (P : Before) : Set ℕ :=
  {x | ∃ s, acts x.unpair.1 s ∧ (chosen P x.unpair.1 s).getD x.unpair.2 false}

variable {P : Before} {B : Set ℕ}

theorem chosen_computable (hp : Computable₂ P) : Computable₂ (chosen P) := by
  have hr : Primrec (fun a : (ℕ × ℕ) × Pools => run a.1.1 a.1.2 a.2) :=
    run_pr (.comp .fst .fst) (.comp .snd .fst) .snd
  unfold Computable₂
  refine (vector_pr.to_comp.comp .fst (hr.to_comp.comp (Computable.id.pair hp))).of_eq ?_
  intro v
  rfl

theorem ce_D (hp : Computable₂ P) : CE (D P) := by
  have hu : Primrec (fun z : ℕ × ℕ => z.1.unpair) := Primrec.unpair.comp .fst
  have he := Primrec.fst.comp hu
  have ht : Computable₂ (fun (x s : ℕ) => acts x.unpair.1 s &&
      (chosen P x.unpair.1 s).getD x.unpair.2 false) := by
    unfold Computable₂
    refine (Primrec.and.to_comp.comp (acts_pr.comp he .snd).to_comp
      ((Primrec.list_getD false).to_comp.comp ((chosen_computable hp).comp he.to_comp .snd)
        (Primrec.snd.comp hu).to_comp)).of_eq ?_
    intro v
    rfl
  refine (Partrec.rfind ht.partrec.to₂).dom_re.of_eq fun x => ?_
  refine Nat.rfind_dom.trans ?_
  simp [D]

/-- No other action can affect this batch. Different e use disjoint inputs,
and the same e cannot act a second time. -/
theorem D_bit (hs : acts e s) (i : ℕ) :
    (D P).boolIndicator (Nat.pair e i) = (chosen P e s).getD i false := by
  rw [Bool.eq_iff_iff, ← Set.mem_iff_boolIndicator]
  simp only [D, Set.mem_ofPred_eq, Nat.unpair_pair]
  exact ⟨fun ⟨t, ht, hv⟩ => acts_unique ht hs ▸ hv, fun hv => ⟨s, hs, hv⟩⟩

theorem D_vector (hs : acts e s) :
    (inputs e).map (D P).boolIndicator = chosen P e s := by
  have hl : (chosen P e s).length = endpoint e + 1 := (run_spec hs (P e s)).excludes.1
  simp only [inputs, List.map_map, Function.comp_def, D_bit hs]
  apply List.ext_getElem (by simp [hl])
  intro i hi hi'
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi']
  rfl

/-- The finite batch gives all its true answers on the common longer prefix. -/
theorem joint_correct (hs : acts e s)
    (h : ∀ x, ∃ t T, tableAt e t x = some T ∧ readTable T (bits B T.1) = (D P).boolIndicator x) :
    Rows.eval (joint e s) (bits B (endpoint (s+1))) = chosen P e s := by
  rw [joint, Rows.eval_tabulate _ (length_bits ..), ← D_vector hs]
  apply List.map_congr_left
  intro x hx
  obtain ⟨T, ht, hu⟩ := (ready_iff.mp (acts_iff.mp hs).1).2 x hx
  obtain ⟨t, U, ht', hv⟩ := h x
  have eq := (tableAt_mono (le_max_left s t) ht).symm.trans
    (tableAt_mono (le_max_right s t) ht')
  obtain rfl := Option.some.inj eq
  simp only [answer, ht, Option.getD_some, readTable, take_bits B hu]
  rw [← hv, readTable, take_bits B le_rfl]

def retained (P : Before) (e s n : ℕ) := (run e s (P e s)).2.getD (n-e) []

def Keeps (P : Before) (T : ℕ → Triple) : Prop :=
  ∀ e s, acts e s → ∀ n, e ≤ n → n ≤ s →
    (T n).1 ∈ retained P e s n ∧ (T n).2.1 ∈ retained P e s n ∧ (T n).2.2 ∈ retained P e s n

theorem diagonal (hh : ∀ e s, acts e s → ∀ n, e ≤ n → n ≤ s → Honors B n (retained P e s n)) :
    ¬ D P ≤ᵗᵗ B := by
  intro h
  obtain ⟨e, he⟩ := tt_iff_table_index.mp h
  obtain ⟨s, hs⟩ := acts_of_total (e := e) fun x => by
    obtain ⟨t, T, ht, _⟩ := he x
    exact ⟨t, T, ht⟩
  have hle := (ready_iff.mp (acts_iff.mp hs).1).1
  have hne := (run_spec hs (P e s)).excludes.2 B
    (fun n hn hlt => hh e s hs n hn (by omega))
  rw [show e+(s+1-e) = s+1 by omega] at hne
  exact hne (joint_correct hs he).symm

theorem diagonal_of_shape {T : ℕ → Triple} (hk : Keeps P T)
    (hv : ∀ n, Triple.Valid (endpoint n) (endpoint (n+1)) (T n))
    (hb : Shape endpoint T B) : ¬ D P ≤ᵗᵗ B := by
  apply diagonal
  intro e s hs n hn hns
  obtain ⟨ha, hb', hc⟩ := hk e s hs n hn hns
  obtain ⟨_, hab, hbc, _⟩ := hv n
  rcases hb n with h | h
  · exact ⟨_, ha, _, hb', hab, h⟩
  · exact ⟨_, ha, _, hc, hab.trans hbc, h⟩

end Action

theorem conclude_of_persistence {P : Action.Before} {H : History} {T : ℕ → Triple}
    {φ : Numbering} (hp : Computable₂ P) (hh : Computable₂ H) (hl : Leftward endpoint H)
    (ht : Settles H T) (hk : Action.Keeps P T) (hφ : Acceptable φ)
    (hb : Shape endpoint T (MIN φ)) (hc : OddCoding T FIN (MIN φ)) :
    (¬ K ≤ᵗᵗ MIN φ) ∧ MIN φ ≡ʷᵗᵗ K' :=
  conclude_of_history endpoint_pr.to_comp hh hl ht (Action.ce_D hp)
    (fun _ => Action.diagonal_of_shape hk (ht.valid hl)) hφ hb hc

end MinimalIndices
