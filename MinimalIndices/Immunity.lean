module
public import MinimalIndices.Main
public import Mathlib.Data.Set.Finite.Lattice

/-! # Immunity of the constructed set of minimal indices

The set R of requirements that act is 1-complete. We use this directly to
produce late actions. Once every point below the current triple in an
interval has entered Wₑ, a later action on that interval forces all its
final minimal indices into Wₑ. -/

@[expose] public section
namespace MinimalIndices

/-- An infinite set with no infinite co-c.e. subset. -/
def Pi01Immune (A : Set ℕ) : Prop :=
  A.Infinite ∧ ∀ B : Set ℕ, CE Bᶜ → B ⊆ A → B.Finite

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

/-- Simultaneous self-reference. Reduce the test on the two indices
returned by θ_c(⟨c,k⟩) to R, then let c be a program that returns the
reducing function at ⟨c,k⟩ and ⟨c,k+1⟩. -/
private theorem sequence_for {P : ℕ → ℕ → Prop}
    (hp : REPred fun q : ℕ × ℕ => P q.1 q.2) :
    ∃ u : ℕ → ℕ, Function.Injective u ∧ ∀ k, u k ∈ R ↔ P (u k) (u (k+1)) := by
  let test := fun p : ℕ =>
    (θ p.unpair.1 p).bind fun z => Part.assert (P z.unpair.1 z.unpair.2) fun _ => Part.some ()
  have htest : Partrec test := by
    have hθ := acceptable_θ.1.comp (Computable.fst.comp Computable.unpair) Computable.id
    exact hθ.bind (Partrec.comp hp (Computable.unpair.comp Computable.snd)).to₂
  obtain ⟨f, hf, hi, he⟩ := R_complete (A := {p | (test p).Dom}) htest.dom_re
  let next := fun p : ℕ => Nat.pair p.unpair.1 (p.unpair.2 + 1)
  have hn : Primrec next := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair))
  let g := fun p => Nat.pair (f p) (f (next p))
  have hg : Computable g := Primrec₂.natPair.to_comp.comp hf (hf.comp hn.to_comp)
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp hg.partrec)
  let a := Encodable.encode c
  have ha (x : ℕ) : θ a x = Part.some (g x) := by
    simp [θ, code, a, hc]
  refine ⟨fun k => f (Nat.pair a k), fun _ _ h => (Nat.pair_eq_pair.mp (hi h)).2, ?_⟩
  intro k
  refine (he (Nat.pair a k)).symm.trans ?_
  change (test (Nat.pair a k)).Dom ↔ _
  simp [test, ha, g, next, Part.assert]


/-- No effective observation that eventually succeeds on every finite
prefix can see all its eventual actions on infinitely many prefixes.
For each k, u k waits for a successful observation through u (k+1)
which has not yet seen u k act. These pairs cover a tail even though
the sequence need not be increasing. -/
theorem late_action {Q : ℕ → ℕ → Prop} (hq : PrimrecRel Q)
    (hex : ∀ j, ∃ t, j ≤ t ∧ Q j t) :
    ∃ N, ∀ n ≥ N, ∃ i j t s, i ≤ n ∧ n ≤ j ∧ j ≤ t ∧ Q j t ∧ t ≤ s ∧ acts i s := by
  let P := fun i j : ℕ => ∃ t, j ≤ t ∧ Q j t ∧ ∀ r < t, ¬ acts i r
  have hp : REPred fun q : ℕ × ℕ => P q.1 q.2 := by
    have hnot : PrimrecRel (fun r i : ℕ => ¬ acts i r) :=
      PrimrecPred.not (Primrec.eq.comp (acts_pr.comp .snd .fst) (.const true))
    have ht : PrimrecPred fun p : (ℕ × ℕ) × ℕ =>
        p.1.2 ≤ p.2 ∧ Q p.1.2 p.2 ∧ ∀ r < p.2, ¬ acts p.1.1 r :=
      (Primrec.nat_le.comp (.comp .snd .fst) .snd).and
        ((hq.comp (.comp .snd .fst) .snd).and
          (hnot.forall_lt.comp .snd (.comp .fst .fst)))
    obtain ⟨d, hd⟩ := ht.computablePred
    refine (Partrec.rfind hd.partrec.to₂).dom_re.of_eq fun q => ?_
    refine Nat.rfind_dom.trans ?_
    simp [P]
  obtain ⟨u, hu, he⟩ := sequence_for hp
  refine ⟨u 0, fun n hn => ?_⟩
  have cross : ∃ k, u k ≤ n ∧ n < u (k+1) := by
    by_contra h
    have small (k : ℕ) : u k ≤ n := by
      induction k with
      | zero => exact hn
      | succ k ih => exact le_of_not_gt fun hl => h ⟨k, ih, hl⟩
    apply Set.infinite_range_of_injective hu
    exact (Set.finite_le_nat n).subset (by rintro _ ⟨k, rfl⟩; exact small k)
  obtain ⟨k, hk, hnext⟩ := cross
  have hr : u k ∈ R := by
    by_contra h
    obtain ⟨t, ht, hq'⟩ := hex (u (k+1))
    exact h ((he k).mpr ⟨t, ht, hq', fun r _ ha => h ⟨r, ha⟩⟩)
  obtain ⟨t, ht, hq', hwait⟩ := (he k).mp hr
  obtain ⟨s, hs⟩ := hr
  exact ⟨_, _, t, s, hk, hnext.le, ht, hq', le_of_not_gt fun h => hwait s h hs, hs⟩

end Action

namespace Construction

open Schedule

/-- Everything in Iₙ strictly to the left of the current triple has
already been excluded from the proposed co-c.e. subset. -/
private def Cleared (e n t : ℕ) : Prop :=
  ∀ x ∈ pool n, (history n t).1 ≤ x ∨ x ∈ Ws e t

private theorem cleared_pr (e : ℕ) : PrimrecRel (Cleared e) := by
  have ht : PrimrecRel (fun (x : ℕ) (p : ℕ × ℕ) =>
      (history p.1 p.2).1 ≤ x ∨ x ∈ Ws e p.2) :=
    (Primrec.nat_le.comp (Primrec.fst.comp (history_pr.comp (.comp .fst .snd)
      (.comp .snd .snd))) .fst).or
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
  rw [hs t (by omega)]
  exact or_iff_not_imp_left.mpr fun hlt => Ws_mono e (by omega : u ≤ t) x
    (hu x (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, lt_of_not_ge hlt⟩))

/-- An action at stage s affects every interval from i through s. Even
if there are further injuries, no point at or above the old left endpoint
can ever be minimal in that interval. -/
private theorem after_action {i n s t x : ℕ} (hi : i ≤ n) (hn : n ≤ s)
    (ht : t ≤ s) (ha : Action.acts i s) (hx : x ∈ pool n) (hm : x ∈ MIN φ) :
    x < (history n t).1 := by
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
  have hle : t ≤ v := ht.trans ((Nat.le_succ s).trans (Nat.right_le_pair ..))
  have hbefore : (history n v).1 ≤ (history n t).1 := by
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

/-- Beyond a single interval, a late action forces every remaining
minimal index into Wₑ. -/
theorem finite_complement_of_subset {e : ℕ} (h : (W e)ᶜ ⊆ MIN φ) :
    ((W e)ᶜ).Finite := by
  let Q := fun j t : ℕ => ∀ n < j+1, Cleared e n t
  have hq : PrimrecRel Q :=
    (cleared_pr e).forall_lt.comp (Primrec.succ.comp .fst) .snd
  have hex (j : ℕ) : ∃ t, j ≤ t ∧ Q j t := by
    choose r hr using eventually_cleared h
    refine ⟨max j ((Finset.range (j+1)).sup r), le_max_left _ _, fun n hn => hr n _ ?_⟩
    exact (Finset.le_sup (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  obtain ⟨N, hN⟩ := Action.late_action hq hex
  refine (Set.finite_le_nat (endpoint N)).subset fun x hx => ?_
  show x ≤ endpoint N
  apply le_of_not_gt
  intro hlarge
  obtain ⟨n, hn⟩ := locate ((low N).trans hlarge.le)
  have hNn : N ≤ n := by
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge (endpoint_strict.monotone hlt)) (hlarge.trans (mem_pool.mp hn).2)
  obtain ⟨i, j, t, s, hi, hj, hjt, hclear, hts, ha⟩ := hN n hNn
  have hlt := after_action hi (hj.trans (hjt.trans hts)) hts ha hn (h hx)
  have he := (hclear n (by omega) x hn).resolve_left (not_le.mpr hlt)
  exact hx ((mem_W_iff e x).mpr ⟨t, he⟩)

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

end Construction
end MinimalIndices
