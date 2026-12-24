module
public import MinimalIndices.Graph

/-! # Consistency and the limit of each row

Once a non-copy row receives a value it can never become a copy. If its
triple is abandoned, the row moves into the total-zero region. These facts
give an exact description of the union before we extract the numbering. -/

@[expose] public section
namespace MinimalIndices.Construction

open Schedule Encodable

variable {n m s t x y v : ℕ} {T : ℕ → Triple}

theorem low (n : ℕ) : 2 ≤ endpoint n :=
  (show 2 = endpoint 0 from rfl).le.trans (endpoint_strict.monotone (Nat.zero_le n))

theorem pool_low (h : x ∈ pool n) : 2 ≤ x := (low n).trans (mem_pool.mp h).1

theorem locate (h : 2 ≤ x) : ∃ n, x ∈ pool n := by
  have he : ∃ n, x < endpoint (n+1) := ⟨x, by have := le_endpoint (x+1); omega⟩
  refine ⟨Nat.find he, mem_pool.mpr ⟨?_, Nat.find_spec he⟩⟩
  cases hh : Nat.find he with
  | zero => exact h
  | succ n =>
    exact le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))

theorem index_le (hx : x ∈ pool n) (hy : y ∈ pool m) (h : y ≤ x) : m ≤ n := by
  by_contra! hlt
  have := endpoint_strict.monotone (show n+1 ≤ m by omega)
  rw [mem_pool] at hx hy
  omega

theorem unique_interval (hx : x ∈ pool n) (hy : x ∈ pool m) : m = n :=
  le_antisymm (index_le hx hy le_rfl) (index_le hy hx le_rfl)

theorem G_cases : (x,y,v) ∈ G ↔ (x = 1 ∧ v = 0) ∨
    ∃ n, x ∈ pool n ∧ ∃ s, encode (x,y,v) ≤ s ∧ n ≤ s ∧ output g n s x y = some v := by
  rw [mem_G]
  simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨s, hs, h | ⟨n, hn, hx, hv⟩⟩
    · exact .inl h
    · exact .inr ⟨n, hx, s, hs, hn, hv⟩
  · rintro (h | ⟨n, hx, s, hs, hn, hv⟩)
    · exact ⟨_, le_rfl, .inl h⟩
    · exact ⟨s, hs, .inr ⟨n, hn, hx, hv⟩⟩

theorem G_small (hx : x < 2) : (x,y,v) ∈ G ↔ x = 1 ∧ v = 0 := by
  rw [G_cases]
  exact or_iff_left fun ⟨_, h, _⟩ => (not_le.mpr hx) (pool_low h)

theorem G_pool (hx : x ∈ pool n) : (x,y,v) ∈ G ↔
    ∃ s, encode (x,y,v) ≤ s ∧ n ≤ s ∧ output g n s x y = some v := by
  have := pool_low hx
  rw [G_cases, or_iff_right (by omega)]
  exact ⟨fun ⟨m, hm, h⟩ => unique_interval hx hm ▸ h, fun h => ⟨n, hx, h⟩⟩

def Copy (n x : ℕ) : Prop :=
  n % 2 = 0 ∧ (x = last n ∨ ∃ t, (history n t).2.1 = x)

theorem copies_iff : copies n s x ↔ n % 2 = 0 ∧
    (x = last n ∨ ∃ t ≤ finish s, (history n t).2.1 = x) := by
  simp only [copies, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, mem_middles]

theorem copies_copy (h : copies n s x) : Copy n x := by
  obtain ⟨he, hl | ⟨t, _, ht⟩⟩ := copies_iff.mp h
  · exact ⟨he, .inl hl⟩
  exact ⟨he, .inr ⟨t, ht⟩⟩

theorem Copy.eventually (h : Copy n x) : ∃ u, ∀ s ≥ u, copies n s x := by
  obtain ⟨he, hl | ⟨t, ht⟩⟩ := h
  · exact ⟨0, fun _ _ => copies_iff.mpr ⟨he, .inl hl⟩⟩
  exact ⟨t, fun s hs => copies_iff.mpr ⟨he, .inr ⟨t, hs.trans (le_finish s), ht⟩⟩⟩

/-- Any middle chosen later is unchanged or strictly to the left of
the whole region on which the current stage can write zeros. -/
theorem copies_of_active (h : Copy n x) (ha : (history n (finish s)).1 ≤ x) :
    copies n s x := by
  apply copies_iff.mpr
  refine ⟨h.1, ?_⟩
  rcases h.2 with hl | ⟨t, rfl⟩
  · exact .inl hl
  right
  rcases le_total t (finish s) with h | h
  · exact ⟨t, h, rfl⟩
  rcases leftward.later n h with he | hlt
  · exact ⟨finish s, le_rfl, by rw [he]⟩
  obtain ⟨_, _, hbc, _⟩ := valid n t
  omega

theorem live_iff {u : Triple} {r : ℕ} : live u r x y ↔
    u.1 ≤ x ∧ (u.2.2 ≤ x ∨ y.unpair.1 = u.1 ∧ (x = u.1 ∨ y.unpair.2 < cutoff u.2.1 r x)) := by
  simp [live]

theorem G_copy (hx : x ∈ pool n) (hc : Copy n x) :
    (x,y,v) ∈ G ↔ v ∈ θ (n/2) y := by
  rw [G_pool hx, mem_θ_iff]
  constructor
  · rintro ⟨s, _, _, hv⟩
    by_cases h : copies n s x
    · exact ⟨s, by simpa only [output, h, Bool.cond_true, Option.mem_def] using hv⟩
    simp only [output, Bool.cond_eq_ite, ite_eq_right h] at hv
    split at hv
    · rename_i hl
      exact (h (copies_of_active hc (live_iff.mp hl).1)).elim
    contradiction
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu⟩ := hc.eventually
    let s := max (max t u) (max (encode (x,y,v)) n)
    have hs : u ≤ s := by unfold s; omega
    refine ⟨s, by unfold s; omega, by unfold s; omega, ?_⟩
    simp only [output, hu s hs, Bool.cond_true]
    exact θs_mono (show t ≤ s by unfold s; omega) ht

theorem growth_mono (n b : ℕ) (h : s ≤ t) : growth g n b s ≤ growth g n b t := by
  have le {A B : List ℕ} (hn : A.Nodup) (hs : ∀ z ∈ A, z ∈ B) : A.length ≤ B.length := by
    rw [← List.toFinset_card_of_nodup hn]
    exact (Finset.card_le_card (show A.toFinset ⊆ B.toFinset from fun z hz =>
      List.mem_toFinset.mpr (hs z (List.mem_toFinset.mp hz)))).trans (List.toFinset_card_le B)
  unfold growth
  split
  · exact le (Vs_nodup ..) (Vs_mono increasing _ h)
  exact le (Ws_nodup ..) (Ws_mono _ h)

theorem live_mono {u : Triple} {r r' : ℕ} (h : r ≤ r') (hl : live u r x y) :
    live u r' x y := by
  simp only [live_iff, cutoff] at hl ⊢
  split <;> grind

def Domain (n : ℕ) (u : Triple) (x y : ℕ) : Prop :=
  ∃ s, live u (growth g n u.2.1 s) x y

theorem G_ordinary (ht : Settles history T) (hx : x ∈ pool n) (hc : ¬ Copy n x) :
    (x,y,v) ∈ G ↔ v = 0 ∧ Domain n (T n) x y := by
  obtain ⟨t, hT⟩ := ht n
  have hn (s : ℕ) : ¬ copies n s x := fun h => hc (copies_copy h)
  rw [G_pool hx]
  constructor
  · rintro ⟨s, _, _, hv⟩
    simp only [output, Bool.cond_eq_ite, ite_eq_right (hn s)] at hv
    split at hv
    · rename_i hl
      refine ⟨(Option.some.inj hv).symm, s, ?_⟩
      let u := max t (finish s)
      rcases leftward.later n (show finish s ≤ u from le_max_right ..) with he | hlt
      · rw [← hT u (le_max_left ..), he]
        exact hl
      obtain ⟨_, hab, hbc, _⟩ := valid n u
      have := (live_iff.mp hl).1
      rw [← hT u (le_max_left ..), live_iff]
      exact ⟨by omega, .inl (by omega)⟩
    contradiction
  · rintro ⟨rfl, r, hl⟩
    let s := max (max t r) (max (encode (x,y,0)) n)
    have hs : t ≤ finish s := (show t ≤ s by unfold s; omega).trans (le_finish s)
    refine ⟨s, by unfold s; omega, by unfold s; omega, ?_⟩
    have h := live_mono (growth_mono n _ (show r ≤ s by unfold s; omega)) hl
    simp only [output, Bool.cond_eq_ite, ite_eq_right (hn s), hT _ hs, h, ite_true]

theorem single_valued (ht : Settles history T) (x y v w : ℕ)
    (hv : (x,y,v) ∈ G) (hw : (x,y,w) ∈ G) : v = w := by
  rcases lt_or_ge x 2 with h | h
  · exact ((G_small h).mp hv).2.trans ((G_small h).mp hw).2.symm
  obtain ⟨n, hx⟩ := locate h
  by_cases hc : Copy n x
  · exact Part.mem_unique ((G_copy hx hc).mp hv) ((G_copy hx hc).mp hw)
  exact ((G_ordinary ht hx hc).mp hv).1.trans ((G_ordinary ht hx hc).mp hw).1.symm

theorem last_mem (n : ℕ) : last n ∈ pool n := by
  rw [mem_pool, last]
  have := endpoint_gap n
  omega

theorem middle_mem (ht : Settles history T) (n : ℕ) : (T n).2.1 ∈ pool n := by
  obtain ⟨ha, hab, hbc, hc⟩ := ht.valid leftward n
  rw [mem_pool]
  omega

theorem middle_copy (ht : Settles history T) (he : n % 2 = 0) :
    Copy n (T n).2.1 := by
  obtain ⟨s, hs⟩ := ht n
  exact ⟨he, .inr ⟨s, by rw [hs s le_rfl]⟩⟩

/-- A former middle and the last index are both to the right of the final block. -/
theorem Copy.position (h : Copy n x) (ht : Settles history T) :
    x = (T n).2.1 ∨ (T n).2.2 ≤ x := by
  obtain ⟨_, _, _, hc⟩ := ht.valid leftward n
  rcases h.2 with hl | ⟨u, hu⟩
  · right
    unfold last at hl
    omega
  obtain ⟨s, hs⟩ := ht n
  have he := hs (max s u) (le_max_left ..)
  rcases leftward.later n (le_max_right s u) with h | h
  · exact .inl (by rw [← he, h, hu])
  obtain ⟨_, hab, _, _⟩ := valid n u
  rw [he] at h
  omega

variable {φ : Numbering}

theorem copy_eq (he : graph φ = G) (hx : x ∈ pool n) (hc : Copy n x) :
    φ x = θ (n/2) := by
  funext y
  apply Part.ext
  intro v
  change (x,y,v) ∈ graph φ ↔ _
  rw [he, G_copy hx hc]

theorem ordinary (he : graph φ = G) (ht : Settles history T) (hx : x ∈ pool n)
    (hc : ¬ Copy n x) : v ∈ φ x y ↔ v = 0 ∧ Domain n (T n) x y := by
  change (x,y,v) ∈ graph φ ↔ _
  rw [he, G_ordinary ht hx hc]

theorem reserved (he : graph φ = G) (m : ℕ) : φ (last (2*m)) = θ m := by
  rw [copy_eq he (last_mem (2*m)) ⟨by omega, .inl rfl⟩, show 2*m/2 = m by omega]

theorem acceptable (he : graph φ = G) (hp : Partrec₂ φ) : Acceptable φ := by
  have h : Primrec (fun m => last (2*m)) :=
    Primrec.nat_sub.comp (endpoint_pr.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (.const 2) .id))) (.const 1)
  exact (acceptable_iff_translates_θ hp).mpr ⟨_, h.to_comp, reserved he⟩

theorem presents (he : graph φ = G) : Presents g φ :=
  ⟨increasing, fun p => by rw [he]; rfl⟩

theorem numbering (ht : Settles history T) : ∃ φ, Acceptable φ ∧ graph φ = G := by
  obtain ⟨φ, hp, he⟩ := numbering_of_ce_graph ce_graph (single_valued ht)
  exact ⟨φ, acceptable he hp, he⟩

end MinimalIndices.Construction
