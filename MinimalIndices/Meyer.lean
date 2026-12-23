module
public import MinimalIndices.Reductions

/-! # Meyer's bounded-use reduction

For an acceptable numbering, the least index of the everywhere undefined
function is a fixed parameter. Wait until all other rows selected by the
oracle prefix have a witnessed input. The same decoder gives the two
false-oracle examples in §2.1.
-/

@[expose] public section
namespace MinimalIndices

variable {φ : Numbering}

theorem least_index (φ : Numbering) (i : ℕ) :
    ∃ j ≤ i, j ∈ MIN φ ∧ φ j = φ i := by
  classical
  have h : ∃ j, φ j = φ i := ⟨i,rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h rfl, ?_, Nat.find_spec h⟩
  intro k hk he
  exact Nat.find_min h hk (he.trans (Nat.find_spec h))

theorem minimal_unique {i j : ℕ} (hi : i ∈ MIN φ) (hj : j ∈ MIN φ)
    (he : φ i = φ j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj i h he).elim
  · exact h
  · exact (hi j h he.symm).elim

namespace Meyer

private def ready (r : ℕ → ℕ) (a : ℕ) (σ : List Bool) (s : ℕ) : Bool :=
  (List.range σ.length).all fun j =>
    (j == a) || !(σ.getD j false) || (Ws (r j) s).any (fun _ => true)

private theorem ready_iff {r : ℕ → ℕ} {a s : ℕ} {σ : List Bool} :
    ready r a σ s ↔ ∀ j < σ.length, j ≠ a → σ.getD j false → ∃ x, x ∈ Ws (r j) s := by
  simp [ready, List.all_eq_true, List.any_eq_true]
  grind

private theorem ready_pr {r : ℕ → ℕ} (hr : Primrec r) (a : ℕ) : Primrec₂ (ready r a) := by
  unfold ready
  apply Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp .fst))
  exact Primrec.or.comp (Primrec.or.comp (Primrec.beq.comp .snd (.const a))
    (Primrec.not.comp ((Primrec.list_getD false).comp (.comp .fst .fst) .snd)))
    (Primrec.list_any (Ws_primrec.comp (hr.comp .snd) (.comp .snd .fst)) (.const true))

private def waitForRows (r : ℕ → ℕ) (a : ℕ) (σ : List Bool) : Part ℕ :=
  Nat.rfind fun s => Part.some (ready r a σ s)

private def decoder (r : ℕ → ℕ) (a e : ℕ) (σ : List Bool) : Part Bool :=
  (waitForRows r a σ).map fun s => (θs e s e).isSome

private theorem decoder_pr {r : ℕ → ℕ} (hr : Primrec r) (a : ℕ) :
    Partrec₂ (decoder r a) := by
  have hw : Partrec (waitForRows r a) := Partrec.rfind (ready_pr hr a).to_comp.partrec₂
  have hv : Primrec₂ fun (p : ℕ × List Bool) (s : ℕ) => (θs p.1 s p.1).isSome :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat _).comp (.comp .fst .fst))).pair (.comp .fst .fst)))
  exact (hw.comp Computable.snd).map hv.to_comp

private theorem wait_dom {r : ℕ → ℕ} {a : ℕ} {σ : List Bool} :
    (waitForRows r a σ).Dom ↔
      ∀ j < σ.length, j ≠ a → σ.getD j false → ∃ x, x ∈ W (r j) := by
  constructor
  · intro h
    have hs := ready_iff.mp (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem h))).symm
    intro j hj hne hjb
    obtain ⟨x,hx⟩ := hs j hj hne hjb
    exact ⟨x, (mem_W_iff _ _).mpr ⟨_,hx⟩⟩
  · intro hall
    have h (j : ℕ) : ∃ s, j < σ.length → j ≠ a → σ.getD j false →
        ∃ x, x ∈ Ws (r j) s := by
      by_cases hj : j < σ.length ∧ j ≠ a ∧ σ.getD j false
      · obtain ⟨x,hx⟩ := hall j hj.1 hj.2.1 hj.2.2
        obtain ⟨s,hs⟩ := (mem_W_iff _ _).mp hx
        exact ⟨s, fun _ _ _ => ⟨x,hs⟩⟩
      · exact ⟨0, fun h₁ h₂ h₃ => (hj ⟨h₁,h₂,h₃⟩).elim⟩
    choose t ht using h
    let s := (Finset.range σ.length).sup t
    refine Nat.rfind_dom.mpr ⟨s, Part.mem_some_iff.mpr (Eq.symm (ready_iff.mpr ?_)),
      fun {_} _ => trivial⟩
    intro j hj ha hb
    obtain ⟨x, hx⟩ := ht j hj ha hb
    exact ⟨x, Ws_mono _ (Finset.le_sup (Finset.mem_range.mpr hj)) x hx⟩

/-- An index whose domain is the tail starting when e enters K. -/
private theorem tail_index (hφ : Acceptable φ) :
    ∃ p : ℕ → ℕ, Computable p ∧ ∀ e s, φ (p e) s = ↑(θs e s e) := by
  have hp : Primrec₂ (fun e s => θs e s e) :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat _).comp .fst)).pair .fst)
  obtain ⟨p, h, he⟩ := hφ.2 (fun e s => ↑(θs e s e)) (Computable.ofOption hp.to_comp)
  exact ⟨p,h,fun e s => congrFun (he e) s⟩

private theorem empty_index (hφ : Acceptable φ) :
    ∃ a ∈ MIN φ, ∀ x, φ a x = Part.none := by
  obtain ⟨t, _, he⟩ := hφ.2 (fun _ _ => Part.none) Partrec.none
  obtain ⟨a, _, ha, ha'⟩ := least_index φ (t 0)
  exact ⟨a, ha, fun x => congrFun (ha'.trans (he 0)) x⟩

private theorem tail_iff {p : ℕ → ℕ}
    (hp : ∀ e s, φ (p e) s = ↑(θs e s e)) (e : ℕ) :
    e ∈ K ↔ ∃ x y, y ∈ φ (p e) x := by
  change (θ e e).Dom ↔ _
  simp only [Part.dom_iff_mem, mem_θ_iff, hp, Part.mem_coe]
  exact exists_comm

private theorem complement_not_ce : ¬ CE Kᶜ := by
  intro h
  obtain ⟨i, hi⟩ := ce_iff_exists_index.mp h
  have hiff : i ∈ K ↔ i ∉ K := by
    change i ∈ W i ↔ i ∉ K
    rw [hi]
    rfl
  exact iff_not_self hiff

/-- The true oracle makes the search terminate and gives the right answer.
The empty oracle always answers false. The full oracle can force divergence. -/
theorem example_oracles (hφ : Acceptable φ) :
    ∃ u : ℕ → ℕ, Computable u ∧
      ∃ d : ℕ → List Bool →. Bool, Partrec₂ d ∧
        (∀ e, K.boolIndicator e ∈ d e (bits (MIN φ) (u e))) ∧
        (∀ e, false ∈ d e (bits ∅ (u e))) ∧
        (∃ e ∈ K, K.boolIndicator e ∉ d e (bits ∅ (u e))) ∧
        ∃ e ∉ K, ¬ (d e (bits Set.univ (u e))).Dom := by
  obtain ⟨r,hr,_,hre⟩ := specialize φ hφ.1
  obtain ⟨a, ha, ha'⟩ := empty_index hφ
  obtain ⟨p, hp, hp'⟩ := tail_index hφ
  have empty (e : ℕ) : false ∈ decoder r a e (bits ∅ (p e + 1)) := by
    have h0 : ready r a (bits ∅ (p e + 1)) 0 := by
      refine ready_iff.mpr fun j hj _ hb => ?_
      rw [length_bits] at hj
      rw [getD_bits _ hj] at hb
      simp [Set.boolIndicator] at hb
    have hz : 0 ∈ waitForRows r a (bits ∅ (p e + 1)) :=
      Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr h0.symm, fun {_} h => by omega⟩
    refine (Part.mem_map_iff _).mpr ⟨0, hz, ?_⟩
    simp [θs, Nat.Partrec.Code.evaln]
  have live (j : ℕ) (hj : j ∈ MIN φ) (hne : j ≠ a) : ∃ x, x ∈ W (r j) := by
    by_contra hn
    apply hne
    apply minimal_unique hj ha
    funext x
    rw [ha']
    apply Part.ext
    intro y
    have hnot : ¬ (φ j x).Dom := fun h =>
      hn ⟨x, show (θ (r j) x).Dom from by rwa [hre]⟩
    exact ⟨fun h => (hnot (Part.dom_iff_mem.mpr ⟨y,h⟩)).elim, by simp⟩
  refine ⟨fun e => p e + 1, Primrec.succ.to_comp.comp hp,
    decoder r a, decoder_pr hr a, ?_, empty, ?_, ?_⟩
  · intro e
    let σ := bits (MIN φ) (p e + 1)
    have dom : (waitForRows r a σ).Dom := by
      refine wait_dom.mpr fun j hj hne hb => live j ?_ hne
      have hlen : j < p e + 1 := by simpa [σ] using hj
      exact ((MIN φ).mem_iff_boolIndicator j).mpr ((getD_bits _ hlen).symm.trans hb)
    obtain ⟨t,ht⟩ := Part.dom_iff_mem.mp dom
    have hs := ready_iff.mp (Part.mem_some_iff.mp (Nat.rfind_spec ht)).symm
    refine (Part.mem_map_iff _).mpr ⟨t, ht, Bool.eq_iff_iff.mpr ?_⟩
    rw [← Set.mem_iff_boolIndicator, Option.isSome_iff_exists]
    constructor
    · rintro ⟨y,hy⟩
      exact Part.dom_iff_mem.mpr ⟨y, (mem_θ_iff _ _ _).mpr ⟨t,hy⟩⟩
    · intro hk
      obtain ⟨j, hj, hm, he⟩ := least_index φ (p e)
      have hne : j ≠ a := by
        rintro rfl
        obtain ⟨x,y,hy⟩ := (tail_iff hp' e).mp hk
        simp [← he, ha'] at hy
      have hb : σ.getD j false := (getD_bits _ (Nat.lt_succ_of_le hj)).trans
        (((MIN φ).mem_iff_boolIndicator j).mp hm)
      obtain ⟨x,hx⟩ := hs j (by simpa [σ] using Nat.lt_succ_of_le hj) hne hb
      have hxt := List.mem_range.mp (List.mem_filter.mp hx).1
      have hw : (θ (r j) x).Dom := (mem_W_iff _ _).mpr ⟨t,hx⟩
      rw [hre, he, hp'] at hw
      obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hw
      exact ⟨y, θs_mono hxt.le (Part.mem_coe.mp hy)⟩
  · have hK : K.Nonempty := by
      by_contra hn
      apply complement_not_ce
      refine (Computable.id (α := ℕ)).partrec.dom_re.of_eq ?_
      exact fun i => ⟨fun _ hi => hn ⟨i,hi⟩, fun _ => trivial⟩
    obtain ⟨e, he⟩ := hK
    refine ⟨e, he, ?_⟩
    rw [Part.eq_some_iff.mpr (empty e), (K.mem_iff_boolIndicator e).mp he]
    simp
  · have hbad : ∃ e ∉ K, p e ≠ a := by
      by_contra! hn
      apply complement_not_ce
      have hc : ComputablePred (fun e => p e = a) :=
        (Primrec.eq.decide.to_comp.comp hp (.const a)).computablePred
      refine hc.to_re.of_eq fun e => ⟨?_, hn e⟩
      intro h hk
      obtain ⟨x,y,hy⟩ := (tail_iff hp' e).mp hk
      simp [h, ha'] at hy
    obtain ⟨e, he, hne⟩ := hbad
    refine ⟨e, he, ?_⟩
    intro hd
    have hh := (wait_dom (r := r) (a := a) (σ := bits Set.univ (p e + 1))).mp hd
    obtain ⟨x,hx⟩ := hh (p e) (by simp) hne
      (by rw [getD_bits _ (Nat.lt_succ_self _)]; simp [Set.boolIndicator])
    apply he
    apply (tail_iff hp' e).mpr
    change (θ (r (p e)) x).Dom at hx
    rw [hre] at hx
    exact ⟨x, Part.dom_iff_mem.mp hx⟩

end Meyer

/-- Meyer, as presented in Schaefer, Theorem 2.11. -/
theorem meyer (hφ : Acceptable φ) : K ≤ʷᵗᵗ MIN φ := by
  obtain ⟨u, hu, d, hd, he, _⟩ := Meyer.example_oracles hφ
  exact ⟨u, hu, d, hd, he⟩

end MinimalIndices
