module
public import MinimalIndices.Limit

/-! # The column argument for the last triple

At an ordinary row inside [a,c), all outputs are zero and the domain
is a nonempty part of column a. We first exclude every earlier copy and
every other column. It then suffices to compare cutoffs within [a,c). -/

@[expose] public section
namespace MinimalIndices.Construction

open Schedule

variable {φ : Numbering} {T : ℕ → Triple} {n x z y v : ℕ}

def Bounded (n b : ℕ) : Prop := ∃ k, ∀ s, growth g n b s ≤ k

theorem left_mem (ht : Settles history T) (n : ℕ) : (T n).1 ∈ pool n := by
  obtain ⟨ha, hab, hbc, hc⟩ := ht.valid leftward n
  rw [mem_pool]
  omega

theorem left_ordinary (ht : Settles history T) (n : ℕ) : ¬ Copy n (T n).1 := by
  intro h
  have := h.position ht
  obtain ⟨_, hab, hbc, _⟩ := ht.valid leftward n
  omega

theorem full_tail (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (hc : (T n).2.2 ≤ x) : v ∈ φ x y ↔ v = 0 := by
  obtain ⟨_, hab, hbc, _⟩ := ht.valid leftward n
  rw [ordinary he ht hx hn]
  exact and_iff_left_iff_imp.mpr fun _ => ⟨0, live_iff.mpr ⟨by omega, .inl hc⟩⟩

theorem small (he : graph φ = G) (h : x < 2) : v ∈ φ x y ↔ x = 1 ∧ v = 0 := by
  change (x,y,v) ∈ graph φ ↔ _
  rw [he, G_small h]

theorem in_column (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (ha : (T n).1 ≤ x) (hc : x < (T n).2.2) :
    v ∈ φ x y ↔ v = 0 ∧ y.unpair.1 = (T n).1 ∧
      (x = (T n).1 ∨ ∃ s, y.unpair.2 < cutoff (T n).2.1 (growth g n (T n).2.1 s) x) := by
  rw [ordinary he ht hx hn]
  simp only [Domain, live_iff, ha, true_and, not_le.mpr hc, false_or]
  grind

theorem nonempty (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (ha : (T n).1 ≤ x) (hc : x < (T n).2.2) :
    0 ∈ φ x (Nat.pair (T n).1 0) := by
  rw [in_column he ht hx hn ha hc, Nat.unpair_pair]
  have := pool_low hx
  exact ⟨rfl, rfl, .inr ⟨0, by unfold cutoff; omega⟩⟩

theorem outside (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (ha : (T n).1 ≤ x) (hc : x < (T n).2.2)
    (hy : y.unpair.1 ≠ (T n).1) : ¬ (φ x y).Dom := by
  intro hd
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hd
  exact hy ((in_column he ht hx hn ha hc).mp hv).2.1

/-- The first nonempty input of θ_j would force its recorded column to be
a. The schedule excludes that column for every relevant j. -/
theorem earlier (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (ha : (T n).1 ≤ x) (hc : x < (T n).2.2)
    (hz : z < x) (heq : φ z = φ x) : z ∈ pool n ∧ ¬ Copy n z ∧ (T n).1 ≤ z := by
  have hw := nonempty he ht hx hn ha hc
  rw [← heq] at hw
  let y := Nat.pair ((T n).1 + 1) 0
  have hout : ¬ (φ z y).Dom := by
    rw [heq]
    exact outside he ht hx hn ha hc (by simp [y])
  rcases lt_or_ge z 2 with h | h
  · have hz1 := ((small he h).mp hw).1
    exact (hout (Part.dom_iff_mem.mpr ⟨0, (small he h).mpr ⟨hz1, rfl⟩⟩)).elim
  obtain ⟨m, hm⟩ := locate h
  by_cases hcopy : Copy m z
  · have eq := (copy_eq he hm hcopy).symm.trans heq
    have hw' : Nat.pair (T n).1 0 ∈ W (m/2) := by
      change (θ (m/2) _).Dom
      rw [← copy_eq he hm hcopy]
      exact Part.dom_iff_mem.mpr ⟨_, hw⟩
    have hmn := index_le hx hm hz.le
    obtain ⟨u, hu, hd⟩ := off_column ht (show 2*(m/2) ≤ n by omega) hw'
    change (θ (m/2) u).Dom at hu
    rw [eq] at hu
    exact (outside he ht hx hn ha hc hd hu).elim
  obtain ⟨_, s, hs⟩ := (ordinary he ht hm hcopy).mp hw
  obtain ⟨hz', htail | ⟨he', _⟩⟩ := live_iff.mp hs
  · exact (hout (Part.dom_iff_mem.mpr ⟨0, (full_tail he ht hm hcopy htail).mpr rfl⟩)).elim
  rw [Nat.unpair_pair] at he'
  have hm' := left_mem ht m
  rw [← he'] at hm'
  obtain rfl := unique_interval (left_mem ht n) hm'
  exact ⟨hm, hcopy, hz'⟩

theorem cutoff_strict {i j r b : ℕ} (h : i < j) : cutoff b r i < cutoff b r j := by
  unfold cutoff
  split <;> split <;> omega

theorem cutoff_max {b : ℕ} (h : x < b ∨ Bounded n b) :
    ∃ u, ∀ t, cutoff b (growth g n b t) x ≤ cutoff b (growth g n b u) x := by
  classical
  rcases h with hx | h
  · exact ⟨0, fun _ => by simp [cutoff, not_le.mpr hx]⟩
  have hmax : ∃ u, growth g n b u = Nat.find h := by
    by_contra hne
    have hlt (s : ℕ) : growth g n b s < Nat.find h :=
      lt_of_le_of_ne (Nat.find_spec h s) fun he => hne ⟨s, he⟩
    have hpos := hlt 0
    exact Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
      (fun s => by have := hlt s; omega)
  obtain ⟨u, hu⟩ := hmax
  exact ⟨u, fun t => by rw [hu]; unfold cutoff; split <;> have := Nat.find_spec h t <;> omega⟩

theorem minimal (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (ha : (T n).1 ≤ x) (hc : x < (T n).2.2)
    (h : x < (T n).2.1 ∨ Bounded n (T n).2.1) : x ∈ MIN φ := by
  intro z hz heq
  obtain ⟨hm, hz', haz⟩ := earlier he ht hx hn ha hc hz heq
  have hzc := hz.trans hc
  obtain ⟨u, hu⟩ := cutoff_max h
  let k := cutoff (T n).2.1 (growth g n (T n).2.1 u) x
  have hiff (i : ℕ) :
      (z = (T n).1 ∨ ∃ s, i < cutoff (T n).2.1 (growth g n (T n).2.1 s) z) ↔
       ∃ s, i < cutoff (T n).2.1 (growth g n (T n).2.1 s) x := by
    have he' : 0 ∈ φ z (Nat.pair (T n).1 i) ↔ 0 ∈ φ x (Nat.pair (T n).1 i) := by rw [heq]
    rw [in_column he ht hm hz' haz hzc, in_column he ht hx hn ha hc] at he'
    simpa only [Nat.unpair_pair, true_and, eq_self, ne_of_gt (haz.trans_lt hz), false_or] using he'
  by_cases hza : z = (T n).1
  · obtain ⟨s, hs⟩ := (hiff k).mp (.inl hza)
    exact not_lt.mpr (hu s) hs
  have hk : 0 < k := by unfold k cutoff; omega
  obtain ⟨s, hs⟩ := ((hiff (k-1)).mpr ⟨u, by change k-1 < k; omega⟩).resolve_left hza
  have hlt := (cutoff_strict (b := (T n).2.1) (r := growth g n (T n).2.1 s) hz).trans_le (hu s)
  change _ < k at hlt
  omega

/-- When the extension count is unbounded every ordinary tail row grows
into the entire a-th column, duplicating the row at a. -/
theorem duplicate_left (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (hb : (T n).2.1 ≤ x) (hc : x < (T n).2.2)
    (hu : ¬ Bounded n (T n).2.1) : φ (T n).1 = φ x := by
  obtain ⟨_, hab, hbc, _⟩ := ht.valid leftward n
  funext y
  apply Part.ext
  intro v
  rw [in_column he ht (left_mem ht n) (left_ordinary ht n) le_rfl (hab.trans hbc),
    in_column he ht hx hn (hab.le.trans hb) hc]
  have hw : ∃ s, y.unpair.2 < growth g n (T n).2.1 s := by
    by_contra h
    exact hu ⟨y.unpair.2, fun s => le_of_not_gt fun hlt => h ⟨s, hlt⟩⟩
  obtain ⟨s, hs⟩ := hw
  exact ⟨fun ⟨hv, hy, _⟩ => ⟨hv, hy, .inr ⟨s, by rw [cutoff, ite_eq_left hb]; omega⟩⟩,
    fun ⟨hv, hy, _⟩ => ⟨hv, hy, .inl rfl⟩⟩

theorem outside_block (he : graph φ = G) (ht : Settles history T)
    (hx : x ∈ pool n) (hn : ¬ Copy n x) (h : x < (T n).1 ∨ (T n).2.2 ≤ x) :
    x ∉ MIN φ := by
  have h2 := pool_low hx
  intro hmin
  rcases h with h | h
  · apply hmin 0 (by omega)
    funext y
    apply Part.ext
    intro v
    rw [small he (by decide), ordinary he ht hx hn]
    simp [Domain, live_iff, not_le.mpr h]
  · apply hmin 1 (by omega)
    funext y
    apply Part.ext
    intro v
    rw [small he (by decide), full_tail he ht hx hn h]
    simp

theorem even_bounded (he : graph φ = G) (hn : n % 2 = 0) (b : ℕ) :
    Bounded n b ↔ b ∈ MIN φ := by
  rw [mem_MIN_iff_bounded (presents he)]
  simp only [Bounded, growth, ite_eq_left hn]

theorem odd_bounded (m b : ℕ) : Bounded (2*m+1) b ↔ m ∈ FIN := by
  rw [mem_FIN_iff]
  simp only [Bounded, growth, ite_eq_right (show (2*m+1)%2 ≠ 0 by omega),
    show (2*m+1)/2 = m by omega]

/-- The last-triple lemma, including the indices outside the triple.
In an even interval the equivalence at b itself is Lemma 3.3. -/
theorem last_triple (he : graph φ = G) (ht : Settles history T) (hx : x ∈ pool n) :
    x ∈ MIN φ ↔ (T n).1 ≤ x ∧ x < (T n).2.2 ∧
      (x < (T n).2.1 ∨ Bounded n (T n).2.1) := by
  obtain ⟨_, hab, hbc, _⟩ := ht.valid leftward n
  by_cases hn : Copy n x
  · rcases hn.position ht with rfl | h
    · simp only [hab.le, hbc, lt_self_iff_false, false_or, true_and, even_bounded he hn.1]
    have hne : x ∉ MIN φ := by
      intro hm
      apply hm (T n).2.1 (hbc.trans_le h)
      rw [copy_eq he (middle_mem ht n) (middle_copy ht hn.1), copy_eq he hx hn]
    simp [hne, not_lt.mpr h]
  constructor
  · intro hm
    have ha := le_of_not_gt (fun h => outside_block he ht hx hn (.inl h) hm)
    have hc := lt_of_not_ge (fun h => outside_block he ht hx hn (.inr h) hm)
    refine ⟨ha, hc, or_iff_not_imp_left.mpr fun h => ?_⟩
    by_contra hu
    exact hm _ (by omega) (duplicate_left he ht hx hn (le_of_not_gt h) hc hu)
  · rintro ⟨ha, hc, h⟩
    exact minimal he ht hx hn ha hc h

theorem shape (he : graph φ = G) (ht : Settles history T) :
    Shape endpoint T (MIN φ) := by
  intro n
  obtain ⟨_, _, hbc, _⟩ := ht.valid leftward n
  by_cases h : Bounded n (T n).2.1
  · right
    intro x h1 h2
    rw [last_triple he ht (mem_pool.mpr ⟨h1, h2⟩)]
    simp [h]
  · left
    intro x h1 h2
    rw [last_triple he ht (mem_pool.mpr ⟨h1, h2⟩)]
    simp only [h, or_false]
    omega

theorem coding (he : graph φ = G) (ht : Settles history T) :
    OddCoding T FIN (MIN φ) := by
  intro m
  obtain ⟨_, hab, hbc, _⟩ := ht.valid leftward (2*m+1)
  rw [last_triple he ht (middle_mem ht (2*m+1))]
  simp [hab.le, hbc, odd_bounded]

theorem realization (ht : Settles history T) :
    ∃ φ, Acceptable φ ∧ Shape endpoint T (MIN φ) ∧ OddCoding T FIN (MIN φ) := by
  obtain ⟨φ, hφ, he⟩ := numbering ht
  exact ⟨φ, hφ, shape he ht, coding he ht⟩

end MinimalIndices.Construction
