import MinimalIndices.Main
import MinimalIndices.Dekker

/-! # Immunity of the constructed set of minimal indices

The set R of requirements that act is 1-complete, so the Tour gives
Π⁰₁-immunity of S(R). For each interval we guess a prefix of R when the
points to the left of its triple have entered Wₑ. Any interval meeting
the proposed co-c.e. subset of MIN must give a correct guess. -/

namespace MinimalIndices

/-- A primitive recursive sequence with n ≤ f n has decidable tail
ranges, so an immune set has to omit arbitrarily late terms. -/
theorem Pi01Immune.omits {A : Set ℕ} (h : Pi01Immune A) {f : ℕ → ℕ}
    (hf : Primrec f) (hle : ∀ n, n ≤ f n) (N : ℕ) :
    ∃ n ≥ N, f n ∉ A := by
  let B : Set ℕ := {x | ∃ n < x+1, N ≤ n ∧ f n = x}
  have hp : PrimrecRel (fun n x : ℕ => N ≤ n ∧ f n = x) :=
    (Primrec.nat_le.comp (.const N) .fst).and (Primrec.eq.comp (hf.comp .fst) .snd)
  have hb : PrimrecPred (· ∈ B) := hp.exists_lt.comp Primrec.succ .id
  by_contra hno
  have hsub : B ⊆ A := by
    rintro x ⟨n, _, hn, rfl⟩
    exact of_not_not fun hn' => hno ⟨n, hn, hn'⟩
  obtain ⟨b, hb'⟩ := (h.2 B hb.not.computablePred.to_re hsub).bddAbove
  let m := max N (b+1)
  have hm : f m ∈ B := ⟨m, Nat.lt_succ_of_le (hle m), le_max_left _ _, rfl⟩
  exact Nat.not_succ_le_self b ((le_max_right N (b+1)).trans ((hle m).trans (hb' hm)))

namespace Action

def R : Set ℕ := {i | ∃ s, acts i s}

theorem ce_R : CE R := by
  refine (Partrec.rfind acts_pr.to_comp.partrec₂).dom_re.of_eq fun i => ?_
  refine Nat.rfind_dom.trans ?_
  simp [R]

/-- The batch is nonempty and every output decodes to a table. A producer
whose domain is either empty or universal therefore acts exactly in the
second case. The uniform index theorem keeps the indices distinct. -/
theorem R_complete {A : Set ℕ} (hA : CE A) :
    OneOneReducible (· ∈ A) (· ∈ R) := by
  let V := fun j : ℕ => {_x : ℕ | j ∈ A}
  have hV : REPred (fun p : ℕ × ℕ => p.2 ∈ V p.1) := Partrec.comp hA Computable.fst
  obtain ⟨f, hf, hi, he⟩ := uniform_index hV
  refine ⟨f, hf.to_comp, hi, fun j => ⟨fun hj => acts_of_total ?_, ?_⟩⟩
  · intro x
    have hx : x ∈ W (f j) := by rw [he]; exact hj
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨s, hs⟩ := (mem_θ_iff _ _ _).mp hy
    exact ⟨s, _, Option.map_eq_some_iff.mpr ⟨y, hs, rfl⟩⟩
  · rintro ⟨s, hs⟩
    let x := Nat.pair (f j) 0
    have hx : x ∈ inputs (f j) :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩
    obtain ⟨_, ht, _⟩ := (ready_iff.mp (acts_iff.mp hs).1).2 x hx
    obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.mp ht
    have hw : x ∈ W (f j) :=
      Part.dom_iff_mem.mpr ⟨y, (mem_θ_iff _ _ _).mpr ⟨s, hy⟩⟩
    rw [he] at hw
    exact hw

open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open scoped Computability

/-- The application of Corollaries 4.6 and 4.9 to this particular R. -/
theorem R_prefix_immune : Pi01Tour.Pi01Immune (prefixSet R) :=
  immune_prefixSet_of_complete fun _ h => R_complete h

/-- Membership of i in R[t] includes all actions through the end of stage t. -/
def ActedBy (i t : ℕ) : Prop := ∃ u < t+1, acts i u

theorem ActedBy.mono {i t v : ℕ} (h : ActedBy i t) (ht : t ≤ v) : ActedBy i v := by
  obtain ⟨u, hu, ha⟩ := h
  exact ⟨u, by omega, ha⟩

theorem R_approximation : ∃ a : Pi01Tour.Approx R,
    ∀ t i, a.bits t i = true ↔ ActedBy i t := by
  classical
  have hact : PrimrecRel (fun u i : ℕ => acts i u = true) :=
    Primrec.eq.comp (acts_pr.comp .snd .fst) (.const true)
  have hp : PrimrecPred fun p : ℕ × ℕ => ActedBy p.1 p.2 :=
    hact.exists_lt.comp (Primrec.succ.comp .snd) .fst
  have hσ : IsSigma ∅ 0 (fun p : ℕ × ℕ => ActedBy p.1 p.2) :=
    isSigma_zero_iff.mpr ⟨_, hp.decide.to_comp.computableIn, fun _ => decide_eq_true_iff⟩
  have hlim (i : ℕ) : i ∈ R ↔ ∃ t, ActedBy i t := by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, u, Nat.lt_succ_self u, hu⟩
    · rintro ⟨_, u, _, hu⟩
      exact ⟨u, hu⟩
  obtain ⟨a, _, ha⟩ := Pi01Tour.enumeration_of_stages hσ
    (fun _ _ _ h hact' => ActedBy.mono hact' h) hlim
  exact ⟨a, ha⟩

/-- The lengths n for which R[s(n)] agrees with R below n form a
finite set. The co-c.e. set used here is the Tour's Approx.persistent. -/
theorem finite_correct_guesses {s : ℕ → ℕ} (hs : Computable s) :
    {n | ∀ i < n, i ∈ R → ActedBy i (s n)}.Finite := by
  obtain ⟨a, ha⟩ := R_approximation
  refine (finite_correct_lengths a R_prefix_immune hs).subset ?_
  intro n hn t ht i hi
  rw [Bool.eq_iff_iff, ha, Set.memBool_eq_true_iff]
  constructor
  · rintro ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  exact fun h => (hn i hi h).mono ht

/-- The late action lemma is also a consequence of the prefix argument. -/
theorem late_action {Q : ℕ → ℕ → Prop} (hq : PrimrecRel Q)
    (hex : ∀ j, ∃ t, j ≤ t ∧ Q j t) :
    ∃ N, ∀ n ≥ N, ∃ i j t s, i ≤ n ∧ n ≤ j ∧ j ≤ t ∧ Q j t ∧ t ≤ s ∧ acts i s := by
  classical
  let P := fun j t => j ≤ t ∧ Q j t
  have hp : PrimrecRel P := PrimrecPred.and Primrec.nat_le hq
  let s := fun n => Nat.find (show ∃ t, P n t from hex n)
  have hs : Computable s := Computable.find (P := P) hp.computablePred hex
  obtain ⟨b, hb⟩ := (finite_correct_guesses hs).bddAbove
  refine ⟨b+1, fun n hn => ?_⟩
  have ht : P n (s n) := Nat.find_spec (hex n)
  by_contra h
  apply Nat.not_succ_le_self b
  refine hn.trans (hb (show ∀ i < n, i ∈ R → ActedBy i (s n) from ?_))
  rintro i hi ⟨u, hu⟩
  exact ⟨u, lt_of_not_ge fun hl => h ⟨i, n, s n, u, hi.le, le_rfl, ht.1, ht.2, by omega, hu⟩, hu⟩

end Action

namespace Construction

open Schedule

/-- Everything in Iₙ strictly to the left of the current triple has
already been excluded from the proposed co-c.e. subset. -/
private def Cleared (e n t : ℕ) : Prop :=
  ∀ x ∈ pool n, (history n (finish t)).1 ≤ x ∨ x ∈ Ws e t

private theorem cleared_pr (e : ℕ) : PrimrecRel (Cleared e) := by
  have ht : PrimrecRel (fun (x : ℕ) (p : ℕ × ℕ) =>
      (history p.1 (finish p.2)).1 ≤ x ∨ x ∈ Ws e p.2) :=
    (Primrec.nat_le.comp (Primrec.fst.comp (history_pr.comp (.comp .fst .snd)
      (finish_pr.comp (.comp .snd .snd)))) .fst).or
      (Enumeration.mem_pr.comp .fst (Ws_primrec.comp (.const e) (.comp .snd .snd)))
  exact ht.forall_mem_list.comp (pool_pr.comp .fst) .id

private theorem eventually_cleared {e : ℕ} (h : (W e)ᶜ ⊆ MIN φ) (n : ℕ) :
    ∃ r, ∀ t ≥ r, Cleared e n t := by
  obtain ⟨T, ht⟩ := leftward.stabilizes
  obtain ⟨s, hs⟩ := ht n
  have hfirst := ((shape φ_graph ht).first n (ht.valid leftward n)).2
  let F := (pool n).toFinset.filter (fun x => x < (T n).1)
  have hF : ↑F ⊆ W e := by
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    by_contra hn
    exact hfirst x (mem_pool.mp (List.mem_toFinset.mp hx)).1 hlt (h hn)
  obtain ⟨u, hu⟩ := common_stage (s := Ws e) (fun _ _ => Ws_mono e) (mem_W_iff e) F hF
  refine ⟨max s u, fun t hst x hx => ?_⟩
  rw [hs (finish t) (by have := le_finish t; omega)]
  exact or_iff_not_imp_left.mpr fun hlt => Ws_mono e (by omega : u ≤ t) x
    (hu x (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, lt_of_not_ge hlt⟩))

/-- An action at stage s affects every interval from i through s. Even
if there are further injuries, no point at or above the old left endpoint
can ever be minimal in that interval. -/
private theorem after_action {i n s t x : ℕ} (hi : i ≤ n) (hn : n ≤ s)
    (ht : t < s) (ha : Action.acts i s) (hx : x ∈ pool n) (hm : x ∈ MIN φ) :
    x < (history n (finish t)).1 := by
  obtain ⟨T, hT⟩ := leftward.stabilizes
  obtain ⟨r, hr⟩ := hT n
  have hlast : x < (T n).2.2 := by
    obtain ⟨hlo, hhi⟩ := mem_pool.mp hx
    rcases shape φ_graph hT n with hb | hb
    · exact ((hb x hlo hhi).mp hm).2.trans (hT.valid leftward n).2.2.1
    · exact ((hb x hlo hhi).mp hm).2
  let v := time i s
  have hmove : (history n (v+1)).2.2 < (history n v).1 := by
    have hm' := (top_spec (sub_pool (v+1) n) (enough (v+1) n)).2.2.2.1
    exact (top_spec (sub_pool v n) (enough v n)).2.2.2.2 _
      ((action_sub ha hi hn).subset hm')
  have hle : finish t ≤ v := by
    rw [finish_eq]
    simp only [v, time, Nat.pair, ite_eq_left (show i < s+1 by omega)]
    have hsq := Nat.mul_le_mul (show t+2 ≤ s+1 by omega) (show t+2 ≤ s+1 by omega)
    omega
  have hbefore : (history n v).1 ≤ (history n (finish t)).1 := by
    rcases leftward.later n hle with he | hlt
    · rw [he]
    obtain ⟨_, hab, hbc, _⟩ := valid n v
    omega
  suffices (T n).2.2 ≤ (history n (v+1)).2.2 from
    (hlast.trans_le this).trans_le (hmove.le.trans hbefore)
  have hl := leftward.later n (le_max_right r (v+1))
  rw [hr _ (le_max_left _ _)] at hl
  rcases hl with he | hlt
  · rw [he]
  obtain ⟨_, hab, hbc, _⟩ := valid n (v+1)
  omega

/-- Find s(n) at the end of a stage ≥ n. The search is separate for
each n, with no test on the earlier intervals. -/
private theorem clearing_stages {e : ℕ} (h : (W e)ᶜ ⊆ MIN φ) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ n, n ≤ s n ∧ Cleared e n (s n) := by
  classical
  let P := fun n t => n ≤ t ∧ Cleared e n t
  have hp : PrimrecRel P := PrimrecPred.and Primrec.nat_le (cleared_pr e)
  have hex (n : ℕ) : ∃ t, P n t := by
    obtain ⟨r, hr⟩ := eventually_cleared h n
    exact ⟨max n r, le_max_left _ _, hr _ (le_max_right _ _)⟩
  exact ⟨_, Computable.find (P := P) hp.computablePred hex, fun n => Nat.find_spec (hex n)⟩

/-- If a point of the complement survives in Iₙ, the guess R[t] at
length n is correct. A later change would place the whole final block
inside the part of Iₙ already covered by Wₑ. -/
private theorem correct_of_hit {e n t x : ℕ} (h : (W e)ᶜ ⊆ MIN φ)
    (ht : n ≤ t) (hc : Cleared e n t) (hx : x ∈ pool n) (hw : x ∉ W e) :
    ∀ i < n, i ∈ Action.R → Action.ActedBy i t := by
  rintro i hi ⟨u, ha⟩
  refine ⟨u, ?_, ha⟩
  apply lt_of_not_ge
  intro hu
  have hlt := after_action hi.le (by omega : n ≤ u) (by omega : t < u) ha hx (h hw)
  exact hw ((mem_W_iff _ _).mpr ⟨t, (hc x hx).resolve_left (not_le.mpr hlt)⟩)

/-- Only finitely many lengths give correct guesses, hence only
finitely many intervals meet the complement of Wₑ. -/
theorem finite_complement_of_subset {e : ℕ} (h : (W e)ᶜ ⊆ MIN φ) :
    ((W e)ᶜ).Finite := by
  obtain ⟨s, hs, hc⟩ := clearing_stages h
  obtain ⟨b, hb⟩ := (Action.finite_correct_guesses hs).bddAbove
  refine (Set.finite_le_nat (endpoint (b+1))).subset fun x hx => ?_
  show x ≤ endpoint (b+1)
  by_cases hl : 2 ≤ x
  · obtain ⟨n, hn⟩ := locate hl
    have hnb : n ≤ b := hb (correct_of_hit h (hc n).1 (hc n).2 hn hx)
    exact (mem_pool.mp hn).2.le.trans (endpoint_strict.monotone (Nat.succ_le_succ hnb))
  exact (le_of_not_ge hl).trans (low _)

/-- The minimal indices of the numbering in Theorem 3.1 are Π⁰₁-immune. -/
theorem φ_MIN_pi01Immune : Pi01Immune (MIN φ) := by
  constructor
  · obtain ⟨T, ht⟩ := leftward.stabilizes
    intro hf
    obtain ⟨b, hb⟩ := Set.Finite.bddAbove (s := MIN φ) hf
    have hv := ht.valid leftward (b+1)
    have hle : (T (b+1)).1 ≤ b := hb ((shape φ_graph ht).first _ hv).1
    exact Nat.not_succ_le_self b (((le_endpoint _).trans hv.1).trans hle)
  · intro B hB h
    obtain ⟨e, he⟩ := ce_iff_exists_index.mp hB
    have hcomp : (W e)ᶜ = B := by rw [he, compl_compl]
    rw [← hcomp] at h ⊢
    exact finite_complement_of_subset h

/-- The same conclusion in the Tour's notation. -/
theorem φ_MIN_tour : Pi01Tour.Pi01Immune (MIN φ) :=
  pi01Immune_iff_tour.mp φ_MIN_pi01Immune

end Construction
end MinimalIndices
