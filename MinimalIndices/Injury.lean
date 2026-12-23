module
public import MinimalIndices.Schedule

/-! # Injury accounting and permanence

The remaining allowance counts future actions and reference programs whose
recorded column can still be a left endpoint. Both sets decrease. Their
definitions use the entire future and appear only in proofs. -/

@[expose] public section
namespace MinimalIndices.Schedule

open Action
open scoped Classical

variable {e n s t : ℕ}

theorem pool_before (e : ℕ) (hns : n ≤ s) :
    current (time e s) n = (before e s).getD n [] := by
  have h : n ≤ time e s := (show n ≤ s+1 by omega).trans (Nat.right_le_pair ..)
  exact ite_eq_left h

theorem action_sub (ha : acts e s) (hen : e ≤ n) (hns : n ≤ s) :
    List.Sublist (current (time e s + 1) n) ((current (time e s) n).drop 3) := by
  rw [time_step (hen.trans hns) hen hns ha, pool_before e hns]
  exact (run_spec ha (before e s)).sub n hen (by omega)

theorem drops (h : current (t+1) n ≠ current t n) :
    List.Sublist (current (t+1) n) ((current t n).drop 3) := by
  rcases (alternatives t n).resolve_left h with ⟨e, s, rfl, ha, hen, hns⟩ | ⟨_, _, he⟩
  · exact action_sub ha hen hns
  rw [he]

theorem shrinks (t n : ℕ) : List.Sublist (current (t+1) n) (current t n) := by
  by_cases h : current (t+1) n = current t n
  · rw [h]
  exact (drops h).trans (List.drop_sublist ..)

theorem later_sub (n : ℕ) (hst : s ≤ t) : List.Sublist (current t n) (current s n) := by
  induction t, hst using Nat.le_induction with
  | base => exact List.Sublist.refl _
  | succ t _ ih => exact (shrinks t n).trans ih

theorem sub_pool (t n : ℕ) : List.Sublist (current t n) (pool n) := by
  simpa only [current_zero] using later_sub n (Nat.zero_le t)

noncomputable def future (t n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun e => ∃ s, acts e s ∧ t ≤ time e s

noncomputable def risks (t n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun j =>
    2*j ≤ n ∧ ∃ s a, column j s = some a ∧ a ∈ current t n

noncomputable def allowance (t n : ℕ) := (future t n).card + (risks t n).card

theorem allowance_le (t n : ℕ) : allowance t n ≤ budget n := by
  have hf : (future t n).card ≤ n+1 := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show future t n ⊆ Finset.range (n+1) from Finset.filter_subset ..)
  have hr : (risks t n).card ≤ n+1 := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show risks t n ⊆ Finset.range (n+1) from Finset.filter_subset ..)
  unfold allowance budget
  omega

theorem future_sub (t n : ℕ) : future (t+1) n ⊆ future t n := by
  intro e he
  obtain ⟨hen, s, ha, hle⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hen, s, ha, by omega⟩

theorem risks_sub (t n : ℕ) : risks (t+1) n ⊆ risks t n := by
  intro j hj
  obtain ⟨hjn, hj, s, a, ha, hm⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hjn, hj, s, a, ha, (shrinks t n).subset hm⟩

theorem allowance_mono (t n : ℕ) : allowance (t+1) n ≤ allowance t n :=
  Nat.add_le_add (Finset.card_le_card (future_sub t n)) (Finset.card_le_card (risks_sub t n))

theorem future_lt (ha : acts e s) (hen : e ≤ n) :
    (future (time e s + 1) n).card < (future (time e s) n).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (future_sub ..)).mpr ⟨e,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), s, ha, le_rfl⟩, ?_⟩
  intro hm
  obtain ⟨_, u, hu, hle⟩ := Finset.mem_filter.mp hm
  rw [acts_unique hu ha] at hle
  omega

theorem risks_lt (hl : 3 ≤ (current t n).length)
    (hb : blocked s n (top (current t n)).1)
    (hd : current (t+1) n = (current t n).drop 3) :
    (risks (t+1) n).card < (risks t n).card := by
  obtain ⟨j, hj, ha⟩ := blocked_iff.mp hb
  obtain ⟨_, hm, _, _, hlt⟩ := top_spec (sub_pool t n) hl
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (risks_sub ..)).mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hj, s, _, ha, hm⟩, ?_⟩
  intro h
  obtain ⟨_, _, u, a, hu, hm'⟩ := Finset.mem_filter.mp h
  rw [hd, column_unique hu ha] at hm'
  exact lt_irrefl _ (hlt _ hm')

theorem allowance_lt (hl : 3 ≤ (current t n).length)
    (h : current (t+1) n ≠ current t n) : allowance (t+1) n < allowance t n := by
  rcases (alternatives t n).resolve_left h with ⟨e, s, rfl, ha, hen, _⟩ | ⟨_, hb, hd⟩
  · exact Nat.add_lt_add_of_lt_of_le (future_lt ha hen) (Finset.card_le_card (risks_sub ..))
  exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card (future_sub ..)) (risks_lt hl hb hd)

theorem width_mono (p : ℕ) : Monotone (width p) := by
  apply monotone_nat_of_le_succ
  intro r
  have h := Rows.le_bound p (width p r) (show 0 < p+1 by omega)
  rw [width]
  omega

theorem reserve (t n : ℕ) :
    width (endpoint n) (allowance t n) ≤ (current t n).length := by
  induction t with
  | zero =>
    rw [current_zero, pool_length]
    exact width_mono _ (allowance_le 0 n)
  | succ t ih =>
    by_cases he : current (t+1) n = current t n
    · rw [he]
      exact (width_mono _ (allowance_mono ..)).trans ih
    have hl := (width_ge_three ..).trans ih
    have hw := (width_mono (endpoint n) (allowance_lt hl he)).trans ih
    rcases (alternatives t n).resolve_left he with ⟨e, s, rfl, ha, hen, hns⟩ | ⟨_, _, hd⟩
    · have hsub := sub_pool (time e s) n
      rw [pool_before e hns] at hsub hw
      rw [time_step (hen.trans hns) hen hns ha]
      exact (run_spec ha (before e s)).reserve n hen (by omega) hsub _ hw
    rw [hd, List.length_drop]
    have h := Rows.le_bound (endpoint n) (width (endpoint n) (allowance (t+1) n))
      (show 0 < endpoint n + 1 by omega)
    rw [width] at hw
    exact h.trans (by omega)

theorem enough (t n : ℕ) : 3 ≤ (current t n).length :=
  (width_ge_three ..).trans (reserve t n)

theorem valid (n t : ℕ) :
    Triple.Valid (endpoint n) (endpoint (n+1)) (history n t) :=
  (top_spec (sub_pool t n) (enough t n)).1

theorem moves (h : current (t+1) n ≠ current t n) :
    (history n (t+1)).2.2 < (history n t).1 := by
  have hm := (top_spec (sub_pool (t+1) n) (enough (t+1) n)).2.2.2.1
  exact (top_spec (sub_pool t n) (enough t n)).2.2.2.2 _ ((drops h).subset hm)

theorem leftward : Leftward endpoint history := by
  refine ⟨valid, fun n t => ?_⟩
  by_cases h : current (t+1) n = current t n
  · exact .inl (congrArg top h)
  exact .inr (moves h)

/-- Count changes of triple, including those made in a single stage. -/
def changes (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => changes n t + if history n (t+1) = history n t then 0 else 1

theorem injury_bound (n t : ℕ) : changes n t ≤ 2*n+2 := by
  have h : changes n t + allowance t n ≤ budget n := by
    induction t with
    | zero => simpa only [changes, zero_add] using allowance_le 0 n
    | succ t ih =>
      rw [changes]
      split
      · have := allowance_mono t n
        omega
      · rename_i hne
        have := allowance_lt (enough t n) (fun h => hne (congrArg top h))
        omega
  exact (Nat.le_add_right _ _).trans h

variable {T : ℕ → Triple}

/-- All three endpoints of every final choice are in each of the retained
sets. The same argument gives the stronger statement for any later time. -/
theorem retained_later (ha : acts e s) (hen : e ≤ n) (hns : n ≤ s) (ht : time e s < t) :
    List.Sublist (current t n) (retained before e s n) := by
  rw [← time_step (hen.trans hns) hen hns ha]
  exact later_sub n ht

theorem keeps (hT : Settles history T) : Keeps before T := by
  intro e s ha n hen hns
  obtain ⟨u, hu⟩ := hT n
  let v := max u (time e s + 1)
  have hs := (retained_later ha hen hns (show time e s < v from le_max_right u (time e s + 1))).subset
  obtain ⟨_, h₁, h₂, h₃, _⟩ := top_spec (sub_pool v n) (enough v n)
  rw [← hu v (le_max_left ..)]
  exact ⟨hs h₁, hs h₂, hs h₃⟩

/-- A recorded column cannot be a final left endpoint. If it were, a
cleanup tick after settling would force a further change. -/
theorem avoids (hT : Settles history T) {j : ℕ} (hj : 2*j ≤ n) (s : ℕ) :
    column j s ≠ some (T n).1 := by
  intro h
  obtain ⟨u, hu⟩ := hT n
  let r := max n (max s u)
  let v := clean r 0
  have hr : n ≤ r := le_max_left ..
  have hs : s ≤ r := (le_max_left ..).trans (le_max_right ..)
  have huv : u ≤ v := (show u ≤ r+1 by unfold r; omega).trans (Nat.left_le_pair ..)
  have hb : blocked r n (history n v).1 := by
    rw [hu v huv]
    exact blocked_iff.mpr ⟨j, hj, column_mono hs h⟩
  have hd : current (v+1) n = (current v n).drop 3 := clean_step (Nat.zero_le _) hr hb
  have hne : current (v+1) n ≠ current v n := by
    intro he
    have hl := congrArg List.length (he.symm.trans hd)
    rw [List.length_drop] at hl
    have := enough v n
    omega
  have hlt := moves hne
  rw [hu v huv, hu (v+1) (by omega)] at hlt
  obtain ⟨_, hab, hbc, _⟩ := hT.valid leftward n
  omega

theorem off_column (hT : Settles history T) {j : ℕ} (hj : 2*j ≤ n) {x : ℕ} (hx : x ∈ W j) :
    ∃ y ∈ W j, y.unpair.1 ≠ (T n).1 := by
  obtain ⟨s, y, hy, he⟩ := column_witness hx
  exact ⟨y, hy, fun h => avoids hT hj s (he.trans (congrArg some h))⟩

theorem diagonalization (hT : Settles history T) :
    CE (D before) ∧ ∀ B, Shape endpoint T B → ¬ D before ≤ᵗᵗ B :=
  ⟨ce_D before_pr.to_comp, fun _ => diagonal_of_shape (keeps hT) (hT.valid leftward)⟩

/-- The schedule lemma, independent of any graph enumeration. -/
theorem schedule :
    ∃ T, Settles history T ∧
      (∀ n j, 2*j ≤ n → ∀ x ∈ W j, ∃ y ∈ W j, y.unpair.1 ≠ (T n).1) ∧
      CE (D before) ∧ ∀ B, Shape endpoint T B → ¬ D before ≤ᵗᵗ B := by
  obtain ⟨T, ht⟩ := leftward.stabilizes
  exact ⟨T, ht, fun _ _ hj _ hx => off_column ht hj hx, diagonalization ht⟩

theorem conclude {φ : Numbering} (ht : Settles history T)
    (hφ : Acceptable φ) (hb : Shape endpoint T (MIN φ)) (hc : OddCoding T FIN (MIN φ)) :
    (¬ K ≤ᵗᵗ MIN φ) ∧ MIN φ ≡ʷᵗᵗ K' :=
  conclude_of_persistence before_pr.to_comp history_pr.to_comp leftward ht (keeps ht) hφ hb hc

end MinimalIndices.Schedule
