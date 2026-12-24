module
public import MinimalIndices.Injury

/-! # Enumerating the graph

The finite computation stores the earlier snapshots in chronological order.
To keep the search finite, stage s considers graph entries of code at most s.
Every assignment needed in the limit persists at all sufficiently late stages. -/

@[expose] public section
namespace MinimalIndices.Construction

open Schedule Encodable Denumerable

abbrev Log := List Snapshot

def past (L : Log) (s : ℕ) := L.getD s []

def last (n : ℕ) := endpoint (n+1) - 1

def copies (n s x : ℕ) : Bool :=
  decide (n % 2 = 0) && (decide (x = last n) || decide (x ∈ middles n s))

def cutoff (b r x : ℕ) := x + if b ≤ x then r else 0

/-- Ordinary rows have value zero. The test specifies their current domains. -/
def live (t : Triple) (r x y : ℕ) : Bool :=
  decide (t.1 ≤ x) && (decide (t.2.2 ≤ x) ||
    (decide (y.unpair.1 = t.1) &&
      (decide (x = t.1) || decide (y.unpair.2 < cutoff t.2.1 r x))))

def growth (g : ℕ → Snapshot) (n b s : ℕ) : ℕ :=
  if n % 2 = 0 then (Vs g b s).length else (Ws (n/2) s).length

def output (g : ℕ → Snapshot) (n s x y : ℕ) : Option ℕ :=
  let t := history n (finish s)
  bif copies n s x then θs (n/2) s y
  else bif live t (growth g n t.2.1 s) x y then some 0 else none

def accepts (g : ℕ → Snapshot) (s : ℕ) (p : GraphEntry) : Bool :=
  (decide (p.1 = 1) && decide (p.2.2 = 0)) ||
    (List.range (s+1)).any (fun n => decide (p.1 ∈ pool n) &&
      decide (output g n s p.1 p.2.1 = some p.2.2))

def report (g : ℕ → Snapshot) (s : ℕ) : Snapshot :=
  ((List.range (s+1)).map (ofNat GraphEntry)).filter (accepts g s)

def appendStage (s : ℕ) (L : Log) : Log :=
  L ++ [past L (s-1) ++ report (past L) s]

def log : ℕ → Log
  | 0 => []
  | s+1 => appendStage s (log s)

def g (s : ℕ) := past (log (s+1)) s

/-! ## Effectivity of the finite computation -/

theorem past_pr : Primrec₂ past := Primrec.list_getD []

theorem Vs_past_pr : Primrec (fun z : Log × ℕ × ℕ => Vs (past z.1) z.2.1 z.2.2) := by
  have hs : Primrec₂ (fun z : Log × ℕ × ℕ => fun s => Vs (past z.1) z.2.1 (s+1)) := by
    let A := (Log × ℕ × ℕ) × ℕ
    have hl : Primrec fun z : A × ℕ => z.1.1.1 := .comp .fst (.comp .fst .fst)
    have he : Primrec fun z : A × ℕ => z.1.1.2.1 := .comp .fst (.comp .snd (.comp .fst .fst))
    have hk := compareRows.comp (he.pair ((past_pr.comp hl .snd).pair
      (past_pr.comp hl (.comp .snd .fst))))
    exact Primrec.list_cons.comp (.const 0) (Coloring.filter_pr
      (Primrec.list_range.comp (Primrec.succ.comp .snd))
      (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp .snd (.const 0))) hk))
  refine (Primrec.nat_casesOn (.comp .snd .snd) (.const [0]) hs).of_eq ?_
  rintro ⟨L, b, _ | s⟩ <;> rfl

section Uniform

variable {α : Type} [Primcodable α] {n s x y r : α → ℕ} {t : α → Triple} {L : α → Log}

theorem live_pr (ht : Primrec t) (hr : Primrec r) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => live (t z) (r z) (x z) (y z)) := by
  have ha := Primrec.fst.comp ht
  have hb := Primrec.fst.comp (Primrec.snd.comp ht)
  have hc := Primrec.snd.comp (Primrec.snd.comp ht)
  have hu := Primrec.unpair.comp hy
  have hk := Primrec.nat_add.comp hx (Primrec.ite (Primrec.nat_le.comp hb hx) hr (.const 0))
  exact Primrec.and.comp (Primrec.nat_le.comp ha hx).decide
    (Primrec.or.comp (Primrec.nat_le.comp hc hx).decide
      (Primrec.and.comp (Primrec.eq.comp (.comp .fst hu) ha).decide
        (Primrec.or.comp (Primrec.eq.comp hx ha).decide
          (Primrec.nat_lt.comp (.comp .snd hu) hk).decide)))

theorem copies_pr (hn : Primrec n) (hs : Primrec s) (hx : Primrec x) :
    Primrec fun z => copies (n z) (s z) (x z) := by
  have hl := Primrec.nat_sub.comp (endpoint_pr.comp (Primrec.succ.comp hn)) (.const 1)
  exact Primrec.and.comp (Primrec.eq.comp (Primrec.nat_mod.comp hn (.const 2)) (.const 0)).decide
    (Primrec.or.comp (Primrec.eq.comp hx hl).decide
      (Enumeration.mem_pr.comp hx (middles_pr.comp hn hs)).decide)

theorem output_pr (hl : Primrec L) (hn : Primrec n) (hs : Primrec s)
    (hx : Primrec x) (hy : Primrec y) :
    Primrec fun z => output (past (L z)) (n z) (s z) (x z) (y z) := by
  have ht := history_pr.comp hn (finish_pr.comp hs)
  have hb := Primrec.fst.comp (Primrec.snd.comp ht)
  have hm := Primrec.nat_div.comp hn (Primrec.const 2)
  have hr : Primrec fun z => growth (past (L z)) (n z) (history (n z) (finish (s z))).2.1 (s z) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hn (.const 2)) (.const 0))
      (Primrec.list_length.comp (Vs_past_pr.comp (hl.pair (hb.pair hs))))
      (Primrec.list_length.comp (Ws_primrec.comp hm hs))
  have hc := Nat.Partrec.Code.primrec_evaln.comp
    ((hs.pair ((Primrec.ofNat _).comp hm)).pair hy)
  exact Primrec.cond (copies_pr hn hs hx) hc
    (Primrec.cond (live_pr ht hr hx hy) (.const (some 0)) (.const none))

end Uniform

theorem report_pr : Primrec₂ (fun s L => report (past L) s) := by
  let A := (ℕ × Log) × GraphEntry
  have hx : Primrec (fun z : A => z.2.1) := .comp .fst .snd
  have hy : Primrec (fun z : A => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have hv : Primrec (fun z : A => z.2.2.2) := .comp .snd (.comp .snd .snd)
  have hs : Primrec (fun z : A => z.1.1) := .comp .fst .fst
  have hl : Primrec (fun z : A => z.1.2) := .comp .snd .fst
  have ho := output_pr (hl.comp (Primrec.fst (β := ℕ))) .snd (hs.comp .fst)
    (hx.comp .fst) (hy.comp .fst)
  have ha : Primrec₂ (fun z : ℕ × Log => accepts (past z.2) z.1) :=
    Primrec.or.comp (Primrec.and.comp (Primrec.eq.comp hx (.const 1)).decide
      (Primrec.eq.comp hv (.const 0)).decide)
      (Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp hs))
        (Primrec.and.comp (Enumeration.mem_pr.comp (hx.comp .fst) (pool_pr.comp .snd)).decide
          (Primrec.eq.comp ho (Primrec.option_some.comp (hv.comp .fst))).decide))
  exact Coloring.filter_pr (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp .fst))
    ((Primrec.ofNat _).comp .snd)) ha

theorem log_pr : Primrec log := by
  have hs : Primrec₂ appendStage := Primrec.list_concat.comp .snd
    (Primrec.list_append.comp (past_pr.comp .snd (Primrec.nat_sub.comp .fst (.const 1))) report_pr)
  refine (Primrec.nat_rec₁ [] hs).of_eq ?_
  intro s
  induction s with
  | zero => rfl
  | succ s ih => simp only [ih, log]

theorem g_pr : Primrec g := past_pr.comp (log_pr.comp Primrec.succ) .id

/-! ## What is visible at a stage -/

theorem log_length (s : ℕ) : (log s).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [log, appendStage, ih]

theorem past_eq {s t : ℕ} (h : t < s) : past (log s) t = g t := by
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    rw [log, appendStage, past, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [log_length]; omega)]
    exact ih

/-- In Vs at stage s, both row comparisons use snapshots strictly before s. -/
theorem Vs_past (s b : ℕ) : Vs (past (log s)) b s = Vs g b s := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [Vs, Vs, past_eq (Nat.lt_succ_self s)]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [past_eq (List.mem_range.mp hi)]

theorem report_eq (s : ℕ) : report (past (log s)) s = report g s := by
  have hr (n b) : growth (past (log s)) n b s = growth g n b s := by
    simp only [growth, Vs_past]
  apply List.filter_congr
  intro p _
  simp only [accepts, output, hr]
  rfl

theorem g_eq (s : ℕ) : g s = past (log s) (s-1) ++ report g s := by
  unfold g at *
  rw [log, appendStage, past, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [log_length])]
  simp only [log_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, report_eq]
  rfl

theorem g_succ (s : ℕ) : g (s+1) = g s ++ report g (s+1) := by
  rw [g_eq, Nat.add_sub_cancel, past_eq (Nat.lt_succ_self s)]

theorem increasing : Increasing g := by
  intro i j h p hp
  induction j, h using Nat.le_induction with
  | base => exact hp
  | succ j _ ih =>
    rw [g_succ]
    exact List.mem_append_left _ ih

def G : Set GraphEntry := {p | ∃ s, p ∈ g s}

theorem ce_graph : CE G := ce_of_stages g_pr.to_comp

theorem mem_G {p : GraphEntry} :
    p ∈ G ↔ ∃ s, encode p ≤ s ∧ accepts g s p := by
  have hr (s : ℕ) : p ∈ report g s ↔ encode p ≤ s ∧ accepts g s p := by
    rw [report, List.mem_filter]
    apply and_congr_left
    intro _
    constructor
    · intro hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      rw [Denumerable.encode_ofNat]
      exact Nat.le_of_lt_succ (List.mem_range.mp hz)
    · intro h
      exact List.mem_map.mpr ⟨encode p, List.mem_range.mpr (by omega), ofNat_encode _⟩
  constructor
  · rintro ⟨s, hs⟩
    induction s with
    | zero =>
      have hz : past (log 0) (0-1) = [] := rfl
      rw [g_eq, hz, List.nil_append] at hs
      exact ⟨0, (hr 0).mp hs⟩
    | succ s ih =>
      rw [g_succ, List.mem_append] at hs
      exact hs.elim ih (fun h => ⟨s+1, (hr _).mp h⟩)
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [g_eq]; exact List.mem_append_right _ ((hr s).mpr hs)⟩

end MinimalIndices.Construction
