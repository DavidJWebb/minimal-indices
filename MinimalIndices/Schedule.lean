module
public import MinimalIndices.Diagonal

/-! # A computable schedule for the first three steps of each stage

Split each stage into individual choices so the even intervals can remember
every middle index. Stage s uses the square shell with maximum coordinate
s+1 in Nat.pair. The first s+1 ticks consider R₀ through Rₛ in order.
The remaining s+2 ticks reject recorded columns, one triple per interval
per tick. Tick zero is idle. Graph updates will use the state after the
whole shell. -/

@[expose] public section
namespace MinimalIndices.Schedule

open Action

/-! ## Record the first convergence of each reference program -/

def seen (j s : ℕ) := (List.range (s+1)).flatMap (Ws j)

def column (j s : ℕ) := (seen j s).head?.map (fun x => x.unpair.1)

def blocked (s n a : ℕ) : Bool :=
  (List.range (n/2+1)).any (fun j => decide (column j s = some a))

theorem column_pr : Primrec₂ column :=
  Primrec.option_map (Primrec.list_head?.comp
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp .snd))
      (Ws_primrec.comp (.comp .fst .fst) .snd)))
    (Primrec.fst.comp (Primrec.unpair.comp .snd))

theorem blocked_pr {α : Type} [Primcodable α] {s n a : α → ℕ}
    (hs : Primrec s) (hn : Primrec n) (ha : Primrec a) :
    Primrec fun z => blocked (s z) (n z) (a z) :=
  Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp
    (Primrec.nat_div.comp hn (.const 2))))
    (Primrec.eq.comp (column_pr.comp .snd (hs.comp .fst))
      (Primrec.option_some.comp (ha.comp .fst))).decide

variable {s t j x a b n : ℕ}

theorem blocked_iff : blocked s n a ↔ ∃ j, 2*j ≤ n ∧ column j s = some a := by
  simp only [blocked, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact exists_congr fun j => and_congr_left fun _ => by omega

theorem column_mono (hst : s ≤ t) (h : column j s = some a) : column j t = some a := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    have he : seen j (t+1) = seen j t ++ Ws j (t+1) := by
      simp only [seen, List.range_succ (n := t+1), List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [column, he, List.head?_append]
    unfold column at ih
    cases hh : (seen j t).head? <;> simp [hh] at ih ⊢
    assumption

theorem column_unique (h : column j s = some a) (h' : column j t = some b) : a = b := by
  exact Option.some.inj ((column_mono (le_max_left s t) h).symm.trans
    (column_mono (le_max_right s t) h'))

theorem column_witness (hx : x ∈ W j) :
    ∃ s y, y ∈ W j ∧ column j s = some y.unpair.1 := by
  obtain ⟨s, hs⟩ := (mem_W_iff j x).mp hx
  have hm : x ∈ seen j s := List.mem_flatMap.mpr
    ⟨s, List.mem_range.mpr (by omega), hs⟩
  cases h : seen j s with
  | nil => simp [h] at hm
  | cons y ys =>
    have hy : y ∈ seen j s := by simp [h]
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hy
    exact ⟨s, y, (mem_W_iff ..).mpr ⟨t, ht⟩, by simp [column, h]⟩

/-! ## One tick and its iteration -/

def time (e s : ℕ) := Nat.pair e (s+1)

def clean (s k : ℕ) := Nat.pair (s+1) k

/-- State at this time has processed the last tick of stage s. -/
def finish (s : ℕ) := clean s (s+1) + 1

def update (i j : ℕ) (S : Pools) (n : ℕ) : List ℕ :=
  let old := S.getD n []
  if i < j then
    bif acts i (j-1) && decide (i ≤ n) && decide (n < j)
    then (run i (j-1) S).2.getD (n-i) [] else old
  else
    bif decide (n < i) && blocked (i-1) n (top old).1 then old.drop 3 else old

def tick (t : ℕ) (S : Pools) : Pools :=
  (List.range (t+1)).map (update t.unpair.1 t.unpair.2 S) ++ [pool (t+1)]

/-- Pools are allocated in advance. No tick can touch n before stage n. -/
def state : ℕ → Pools
  | 0 => [pool 0]
  | t+1 => tick t (state t)

def current (t n : ℕ) := if n ≤ t then (state t).getD n [] else pool n

def before : Before := fun e s => state (time e s)

def history : History := fun n t => top (current t n)

theorem update_pr {α : Type} [Primcodable α] {i j n : α → ℕ} {L : α → Pools}
    (hi : Primrec i) (hj : Primrec j) (hs : Primrec L) (hn : Primrec n) :
    Primrec (fun z => update (i z) (j z) (L z) (n z)) := by
  have old := (Primrec.list_getD []).comp hs hn
  have s := Primrec.nat_sub.comp hj (Primrec.const 1)
  have test := Primrec.and.comp (Primrec.and.comp (acts_pr.comp hi s)
    (Primrec.nat_le.comp hi hn).decide) (Primrec.nat_lt.comp hn hj).decide
  have pick := (Primrec.list_getD []).comp (Primrec.snd.comp (run_pr hi s hs))
    (Primrec.nat_sub.comp hn hi)
  have reject := Primrec.and.comp (Primrec.nat_lt.comp hn hi).decide
    (blocked_pr (Primrec.nat_sub.comp hi (.const 1)) hn (Primrec.fst.comp (top_pr.comp old)))
  exact Primrec.ite (Primrec.nat_lt.comp hi hj) (Primrec.cond test pick old)
    (Primrec.cond reject (Primrec.list_drop.comp (.const 3) old) old)

theorem tick_pr : Primrec₂ tick := by
  have hu : Primrec fun z : (ℕ × Pools) × ℕ => z.1.1.unpair :=
    Primrec.unpair.comp (.comp .fst .fst)
  exact Primrec.list_concat.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp .fst))
      (update_pr (.comp .fst hu) (.comp .snd hu) (.comp .snd .fst) .snd))
    (pool_pr.comp (Primrec.succ.comp .fst))

theorem state_pr : Primrec state := by
  refine (Primrec.nat_rec₁ [pool 0] tick_pr).of_eq ?_
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [ih, state]

theorem current_pr : Primrec₂ current :=
  Primrec.ite (Primrec.nat_le.comp .snd .fst)
    ((Primrec.list_getD []).comp (state_pr.comp .fst) .snd) (pool_pr.comp .snd)

theorem before_pr : Primrec₂ before :=
  state_pr.comp (Primrec₂.natPair.comp .fst (Primrec.succ.comp .snd))

theorem history_pr : Primrec₂ history :=
  top_pr.comp (current_pr.comp .snd .fst)

theorem finish_pr : Primrec finish :=
  Primrec.succ.comp (Primrec₂.natPair.comp Primrec.succ Primrec.succ)

theorem current_zero (n : ℕ) : current 0 n = pool n := by
  cases n with
  | zero => simp only [current, le_refl, ite_true, state, List.getD_cons_zero]
  | succ n => simp [current]

theorem current_succ (t n : ℕ) : current (t+1) n =
    if n ≤ t then update t.unpair.1 t.unpair.2 (state t) n else current t n := by
  unfold current
  rw [state, tick]
  by_cases hn : n ≤ t
  · rw [ite_eq_left (by omega), ite_eq_left hn, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_eq_getElem (by simp; omega), List.getElem_range]
    rfl
  rw [ite_eq_right hn, ite_eq_right hn]
  by_cases he : n = t+1
  · subst n
    rw [ite_eq_left le_rfl, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  rw [ite_eq_right (by omega)]

theorem time_step {e : ℕ} (hes : e ≤ s) (hen : e ≤ n) (hns : n ≤ s) (ha : acts e s) :
    current (time e s + 1) n = retained before e s n := by
  have hnt : n ≤ time e s := (show n ≤ s+1 by omega).trans (Nat.right_le_pair ..)
  rw [current_succ, ite_eq_left hnt]
  simp only [time, Nat.unpair_pair, update, ite_eq_left (show e < s+1 by omega), Nat.add_sub_cancel,
    ha, decide_eq_true hen, decide_eq_true (show n < s+1 by omega), Bool.true_and, Bool.cond_true]
  rfl

theorem clean_step {k : ℕ} (hk : k ≤ s+1) (hn : n ≤ s)
    (hb : blocked s n (history n (clean s k)).1) :
    current (clean s k + 1) n = (current (clean s k) n).drop 3 := by
  have hnt : n ≤ clean s k := (show n ≤ s+1 by omega).trans (Nat.left_le_pair ..)
  rw [current_succ, ite_eq_left hnt, current, ite_eq_left hnt]
  rw [history, current, ite_eq_left hnt] at hb
  simp only [clean] at hb ⊢
  simp only [Nat.unpair_pair, update, ite_eq_right (not_lt.mpr hk), Nat.add_sub_cancel,
    decide_eq_true (show n < s+1 by omega), hb, Bool.true_and, Bool.cond_true]

/-- Every change is either a requirement action or a rejected column. -/
theorem alternatives (t n : ℕ) :
    current (t+1) n = current t n ∨
    (∃ e s, t = time e s ∧ acts e s ∧ e ≤ n ∧ n ≤ s) ∨
    (∃ s, blocked s n (top (current t n)).1 ∧ current (t+1) n = (current t n).drop 3) := by
  rw [current_succ]
  by_cases hn : n ≤ t
  · rw [ite_eq_left hn, current, ite_eq_left hn, update]
    generalize hi : t.unpair.1 = i
    generalize hj : t.unpair.2 = j
    have he : Nat.pair i j = t := by rw [← hi, ← hj, Nat.pair_unpair]
    split
    · by_cases h : acts i (j-1) && decide (i ≤ n) && decide (n < j)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .inr (.inl ⟨i, j-1, by rw [time, show j-1+1 = j by omega, he],
          h.1.1, h.1.2, by omega⟩)
      · left
        simp only [Bool.cond_eq_ite, ite_eq_right h]
    · by_cases h : decide (n < i) && blocked (i-1) n (top ((state t).getD n [])).1
      · exact .inr (.inr ⟨i-1, (Bool.and_eq_true _ _).mp h |>.2, by simp only [h, Bool.cond_true]⟩)
      · left
        simp only [Bool.cond_eq_ite, ite_eq_right h]
  exact .inl (ite_eq_right hn)

/-- This list includes choices replaced during the very stage in which
they were made. It is needed for the persistent copies of θ in even intervals. -/
def middles (n s : ℕ) : List ℕ :=
  (List.range (finish s + 1)).map fun t => (history n t).2.1

theorem middles_pr : Primrec₂ middles :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (finish_pr.comp .snd)))
    (Primrec.fst.comp (Primrec.snd.comp (history_pr.comp (.comp .fst .fst) .snd)))

theorem mem_middles : b ∈ middles n s ↔ ∃ t ≤ finish s, (history n t).2.1 = b := by
  simp [middles, Nat.lt_succ_iff]

theorem finish_eq (s : ℕ) : finish s = (s+2)*(s+2) := by
  simp only [finish, clean, Nat.pair, ite_eq_right (lt_irrefl _)]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_two]
  omega

theorem finish_strict : StrictMono finish := by
  intro i j h
  rw [finish_eq, finish_eq]
  exact Nat.mul_self_lt_mul_self (by omega)

theorem le_finish (s : ℕ) : s ≤ finish s :=
  (show s ≤ s+1 by omega).trans ((Nat.left_le_pair (s+1) (s+1)).trans (Nat.le_succ _))

end MinimalIndices.Schedule
