module
public import MinimalIndices.Numbering
public import MinimalIndices.Lists

/-! # Lemma 3.3 and the uniform upper bound on MIN -/

@[expose] public section
namespace MinimalIndices

open Encodable Denumerable

variable {φ : Numbering}

/-! ## Graphs and the upper bound on MIN -/

abbrev GraphEntry := ℕ × ℕ × ℕ
abbrev Snapshot := List GraphEntry

def graph (φ : Numbering) : Set GraphEntry :=
  {p | p.2.2 ∈ φ p.1 p.2.1}

theorem numbering_of_ce_graph {G : Set GraphEntry} (hG : CE G)
    (huniq : ∀ i x y z : ℕ, (i, x, y) ∈ G → (i, x, z) ∈ G → y = z) :
    ∃ φ : Numbering, Partrec₂ φ ∧ graph φ = G := by
  -- Search simultaneously over a proposed output and a stage of its semidecider.
  obtain ⟨e, he⟩ := ce_iff_exists_index.mp
    (show CE {n | ofNat GraphEntry n ∈ G} from
      Partrec.comp hG (Primrec.ofNat GraphEntry).to_comp)
  let trial := fun (p : ℕ × ℕ) (n : ℕ) =>
    (θs e n.unpair.2 (encode (p.1, p.2, n.unpair.1))).map fun _ => n.unpair.1
  have ht : Primrec₂ trial := by
    have hu : Primrec (fun a : (ℕ × ℕ) × ℕ => a.2.unpair) := Primrec.unpair.comp .snd
    exact Primrec.option_map (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp hu).pair (.const (code e))).pair (Primrec.encode.comp
        ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair (.comp .fst hu))))))
      ((Primrec.fst.comp hu).comp .fst)
  have htrial (i x y : ℕ) : (∃ n, y ∈ trial (i,x) n) ↔ (i,x,y) ∈ G := by
    have hmem : (i,x,y) ∈ G ↔ encode (i,x,y) ∈ W e := by
      rw [he]
      simp
    rw [hmem, mem_W_iff]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hn
      exact ⟨n.unpair.2, Enumeration.mem_codeFiniteStage.mpr ⟨z, hz⟩⟩
    · rintro ⟨s, hs⟩
      obtain ⟨z, hz⟩ := Enumeration.mem_codeFiniteStage.mp hs
      refine ⟨Nat.pair y s, ?_⟩
      simp only [trial, Nat.unpair_pair]
      exact Option.map_eq_some_iff.mpr ⟨z, hz, rfl⟩
  refine ⟨fun i x => Nat.rfindOpt (trial (i,x)), Partrec.rfindOpt ht.to_comp, ?_⟩
  ext ⟨i,x,y⟩
  change y ∈ Nat.rfindOpt (trial (i,x)) ↔ (i,x,y) ∈ G
  refine ⟨fun hy => (htrial i x y).mp (Nat.rfindOpt_spec hy), fun hy => ?_⟩
  obtain ⟨n, hn⟩ := (htrial i x y).mpr hy
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr ⟨n, y, hn⟩)
  rwa [huniq i x y z hy ((htrial i x z).mp (Nat.rfindOpt_spec hz))]

/-- We can check growth before we know the union is single-valued. -/
def Increasing (g : ℕ → Snapshot) : Prop :=
  ∀ ⦃s t : ℕ⦄, s ≤ t → ∀ p ∈ g s, p ∈ g t

structure Presents (g : ℕ → Snapshot) (φ : Numbering) : Prop where
  mono : Increasing g
  limit : ∀ p, p ∈ graph φ ↔ ∃ s, p ∈ g s

theorem exists_presentation (hφ : Partrec₂ φ) :
    ∃ g : ℕ → Snapshot, Computable g ∧ Presents g φ := by
  -- Enumerate the encoded graph using the same stages as for W.
  have hgraph : CE (graph φ) := by
    let test := fun (p : GraphEntry) (y : ℕ) =>
      if y = p.2.2 then some () else none
    have ht : Primrec₂ test :=
      Primrec.ite (Primrec.eq.comp .snd (.comp .snd (.comp .snd .fst)))
        (.const (some ())) (.const none)
    have hp : Partrec (fun p : GraphEntry => φ p.1 p.2.1) :=
      hφ.comp .fst (.comp .fst .snd)
    refine (hp.bind (Computable.ofOption ht.to_comp).to₂).dom_re.of_eq ?_
    intro p
    simp [graph, test, Part.dom_iff_mem, Part.mem_bind_iff]
  obtain ⟨e, he⟩ := ce_iff_exists_index.mp
    (show CE {n | ofNat GraphEntry n ∈ graph φ} from
      Partrec.comp hgraph (Primrec.ofNat GraphEntry).to_comp)
  refine ⟨fun s => (Ws e s).map (ofNat GraphEntry),
    (LIS.map_computable (Primrec.ofNat _).to_comp).comp
      (Ws_primrec.to_comp.comp (.const e) .id), ?_, ?_⟩
  · intro s t hst p hp
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨n, Ws_mono e hst n hn, rfl⟩
  · intro p
    constructor
    · intro hp
      have hh : encode p ∈ W e := by
        rw [he]
        change ofNat GraphEntry (encode p) ∈ graph φ
        rwa [ofNat_encode]
      obtain ⟨s, hs⟩ := (mem_W_iff _ _).mp hh
      exact ⟨s, List.mem_map.mpr ⟨encode p, hs, ofNat_encode p⟩⟩
    · rintro ⟨s, hs⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
      have hh := (mem_W_iff e n).mpr ⟨s, hn⟩
      rw [he] at hh
      exact hh

/-- Does row i of G lie inside row j of H, including the output values? -/
def rowLE (G : Snapshot) (i : ℕ) (H : Snapshot) (j : ℕ) : Bool :=
  G.all fun p => (p.1 != i) || H.contains (j, p.2.1, p.2.2)

/-- Lemma 3.3. At stage s + 1 the latest snapshot available is g s.
Zero is included once, even when e = 0. -/
def Vs (g : ℕ → Snapshot) (e : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | s + 1 =>
    0 :: ((List.range (s + 1)).filter fun n =>
      (n != 0) && (List.range e).any fun j =>
        rowLE (g n) e (g s) j && rowLE (g n) j (g s) e)

def V (g : ℕ → Snapshot) (e : ℕ) : Set ℕ :=
  {n | ∃ s, n ∈ Vs g e s}

variable {g : ℕ → Snapshot}

theorem rowLE_iff {G H : Snapshot} {i j : ℕ} :
    rowLE G i H j = true ↔ ∀ x y, (i,x,y) ∈ G → (j,x,y) ∈ H := by
  simp only [rowLE, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem]
  constructor
  · exact fun h x y hxy => (h (i,x,y) hxy).resolve_left (by simp)
  · rintro h ⟨k,x,y⟩ hp
    by_cases hk : k = i
    · subst k
      exact .inr (h x y hp)
    · exact .inl hk

private theorem row_mono {G H H' : Snapshot} {i j : ℕ}
    (h : ∀ p ∈ H, p ∈ H') (hr : rowLE G i H j) : rowLE G i H' j :=
  rowLE_iff.mpr fun x y hx => h _ (rowLE_iff.mp hr x y hx)

/-- A finite row covered by a limit row is already covered at some stage. -/
private theorem row_eventually (h : Presents g φ) (G : Snapshot) (i j : ℕ)
    (he : ∀ x y, (i,x,y) ∈ G → y ∈ φ j x) :
    ∃ t, rowLE G i (g t) j := by
  induction G with
  | nil => exact ⟨0, by simp [rowLE]⟩
  | cons p G ih =>
    obtain ⟨s, hs⟩ := ih fun x y hx => he x y (List.mem_cons_of_mem _ hx)
    rcases p with ⟨k,x,y⟩
    by_cases hk : k = i
    · subst k
      obtain ⟨t, ht⟩ := (h.limit (j,x,y)).mp (he x y (by simp))
      refine ⟨max s t, rowLE_iff.mpr fun a b hab => ?_⟩
      rcases List.mem_cons.mp hab with hab | hab
      · obtain ⟨rfl, rfl⟩ : a = x ∧ b = y := by simpa using hab
        exact h.mono (le_max_right _ _) _ ht
      · exact h.mono (le_max_left _ _) _ (rowLE_iff.mp hs a b hab)
    · exact ⟨s, rowLE_iff.mpr fun a b hab =>
        rowLE_iff.mp hs a b ((List.mem_cons.mp hab).resolve_left
          (fun heq => hk (congrArg Prod.fst heq).symm))⟩

private theorem mem_Vs_succ {e s n : ℕ} :
    n ∈ Vs g e (s+1) ↔ n = 0 ∨ (n ≤ s ∧ n ≠ 0 ∧ ∃ j < e,
      rowLE (g n) e (g s) j ∧ rowLE (g n) j (g s) e) := by
  simp [Vs, Nat.lt_succ_iff]

private theorem rowLE_pr {α : Type} [Primcodable α]
    {G H : α → Snapshot} {i j : α → ℕ}
    (hg : Primrec G) (hi : Primrec i) (hh : Primrec H) (hj : Primrec j) :
    Primrec fun a => rowLE (G a) (i a) (H a) (j a) := by
  have hmem : Primrec₂ (fun (xs : Snapshot) (p : GraphEntry) => xs.contains p) := by
    have heq : Primrec₂ (fun (p q : GraphEntry) => p == q) :=
      Primrec.eq.decide.of_eq (by intro p q; apply Bool.eq_iff_iff.mpr; simp)
    simp only [List.contains_eq_any_beq]
    exact Primrec.list_any .fst (heq.comp (.comp .snd .fst) .snd)
  unfold rowLE
  exact Primrec.list_all hg (Primrec.or.comp
    (Primrec.not.comp (Primrec.beq.comp (.comp .fst .snd) (hi.comp .fst)))
    (hmem.comp (hh.comp .fst) ((hj.comp .fst).pair (.comp .snd .snd))))

private theorem compareRows : Primrec fun p : ℕ × Snapshot × Snapshot =>
    (List.range p.1).any fun j =>
      rowLE p.2.1 p.1 p.2.2 j && rowLE p.2.1 j p.2.2 p.1 := by
  apply Primrec.list_any (Primrec.list_range.comp .fst)
  have he : Primrec fun p : (ℕ × Snapshot × Snapshot) × ℕ => p.1.1 := .comp .fst .fst
  have hG : Primrec fun p : (ℕ × Snapshot × Snapshot) × ℕ => p.1.2.1 :=
    .comp .fst (.comp .snd .fst)
  have hH : Primrec fun p : (ℕ × Snapshot × Snapshot) × ℕ => p.1.2.2 :=
    .comp .snd (.comp .snd .fst)
  exact Primrec.and.comp (rowLE_pr hG he hH .snd) (rowLE_pr hG .snd hH he)

private def keepEntry (g : ℕ → Snapshot) (p : ℕ × ℕ) (n : ℕ) :=
  (n != 0) && (List.range p.1).any fun j =>
    rowLE (g n) p.1 (g p.2) j && rowLE (g n) j (g p.2) p.1

private theorem keepEntry_comp (hg : Computable g) : Computable₂ (keepEntry g) := by
  have args : Computable fun p : (ℕ × ℕ) × ℕ => (p.1.1, g p.2, g p.1.2) :=
    (Computable.fst.comp .fst).pair ((hg.comp .snd).pair (hg.comp (.comp .snd .fst)))
  have hn : Computable fun p : (ℕ × ℕ) × ℕ => p.2 != 0 :=
    (Primrec.not.comp (Primrec.beq.comp Primrec.snd (.const 0))).to_comp
  refine (Primrec.and.to_comp.comp hn (Computable.comp compareRows.to_comp args)).of_eq ?_
  intro p
  rfl

private theorem Vs_next_comp (hg : Computable g) : Computable₂ fun e s => Vs g e (s+1) := by
  have hl : Computable fun p : ℕ × ℕ => List.range (p.2 + 1) :=
    (Primrec.list_range.comp (Primrec.succ.comp .snd)).to_comp
  have hh := Computable.list_cons.comp (.const 0) (filterWith hl (keepEntry_comp hg))
  refine hh.of_eq ?_
  intro p
  rfl

theorem Vs_computable (hg : Computable g) : Computable₂ (Vs g) := by
  have hs : Computable₂ (fun (p : ℕ × ℕ) t => Vs g p.1 (t + 1)) :=
    (Vs_next_comp hg).comp (Computable.fst.comp .fst) .snd
  refine (Computable.nat_casesOn .snd (.const [0]) hs).of_eq ?_
  rintro ⟨a, _ | b⟩ <;> rfl

theorem Vs_nodup (g : ℕ → Snapshot) (e s : ℕ) : (Vs g e s).Nodup := by
  cases s with
  | zero => simp [Vs]
  | succ s =>
    rw [Vs, List.nodup_cons]
    exact ⟨by simp, List.nodup_range.filter _⟩

theorem Vs_mono (h : Increasing g) (e : ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∀ n ∈ Vs g e s, n ∈ Vs g e t := by
  intro n hn
  have hz (r : ℕ) : 0 ∈ Vs g e r := by cases r <;> simp [Vs]
  cases s with
  | zero =>
    have : n = 0 := by simpa [Vs] using hn
    exact this.symm ▸ hz t
  | succ s =>
    obtain _ | t := t
    · omega
    rw [mem_Vs_succ] at hn ⊢
    rcases hn with rfl | ⟨hns, hn, j, hj, he, hj'⟩
    · exact .inl rfl
    have hst' : s ≤ t := Nat.le_of_succ_le_succ hst
    exact .inr ⟨hns.trans hst', hn, j, hj,
      row_mono (h hst') he, row_mono (h hst') hj'⟩

theorem V_uniformly_ce (hg : Computable g) :
    REPred (fun p : ℕ × ℕ => p.2 ∈ V g p.1) := by
  exact Enumeration.mem_some_stage (s := fun p : ℕ × ℕ => Vs g p.1)
    Computable.snd ((Vs_computable hg).comp (.comp .fst .fst) .snd)

/-- The limit in Lemma 3.3 is nonempty and downward closed. -/
theorem zero_mem_V (g : ℕ → Snapshot) (e : ℕ) : 0 ∈ V g e :=
  ⟨0, by simp [Vs]⟩

theorem mem_V_of_le (h : Increasing g) {m n e : ℕ} (hmn : m ≤ n)
    (hn : n ∈ V g e) : m ∈ V g e := by
  by_cases hm : m = 0
  · exact hm.symm ▸ zero_mem_V _ _
  have hn' : n ≠ 0 := by omega
  obtain ⟨s, hs⟩ := hn
  cases s with
  | zero => simp [Vs, hn'] at hs
  | succ s =>
    obtain ⟨hs, _, j, hj, h₁, h₂⟩ := (mem_Vs_succ.mp hs).resolve_left hn'
    exact ⟨s+1, mem_Vs_succ.mpr (.inr ⟨hmn.trans hs, hm, j, hj,
      rowLE_iff.mpr (fun x y hx => rowLE_iff.mp h₁ x y (h hmn _ hx)),
      rowLE_iff.mpr (fun x y hx => rowLE_iff.mp h₂ x y (h hmn _ hx))⟩)⟩

theorem finite_V_iff_mem_MIN (h : Presents g φ) (e : ℕ) :
    (V g e).Finite ↔ e ∈ MIN φ := by
  -- If two rows coincide, every earlier snapshot of either is eventually
  -- covered by the other. Thus every positive n enters V.
  have seen {i x y t : ℕ} (hp : (i,x,y) ∈ g t) : y ∈ φ i x :=
    (h.limit (i,x,y)).mpr ⟨t, hp⟩
  constructor
  · intro hv j hj hje
    apply (Set.infinite_univ (α := ℕ))
    refine hv.subset fun n _ => ?_
    by_cases hn : n = 0
    · exact ⟨0, by simp [Vs, hn]⟩
    obtain ⟨s, hs⟩ := row_eventually h (g n) e j fun x y hp => hje.symm ▸ seen hp
    obtain ⟨t, ht⟩ := row_eventually h (g n) j e fun x y hp => hje ▸ seen hp
    let u := max n (max s t)
    exact ⟨u+1, mem_Vs_succ.mpr (.inr ⟨le_max_left _ _, hn, j, hj,
      row_mono (h.mono (show s ≤ u by unfold u; omega)) hs,
      row_mono (h.mono (show t ≤ u by unfold u; omega)) ht⟩)⟩
  -- For each earlier row choose a stage witnessing permanent disagreement.
  · intro hmin
    let agrees := fun (i j n : ℕ) => ∀ x y, (i,x,y) ∈ g n → y ∈ φ j x
    have hb (j : ℕ) : ∃ b, j < e → ¬ (agrees e j b ∧ agrees j e b) := by
      by_cases hj : j < e
      · by_contra! hn
        apply hmin j hj
        funext x
        apply Part.ext
        intro y
        constructor
        · intro hy
          obtain ⟨n, hp⟩ := (h.limit (j,x,y)).mp hy
          exact (hn n).2.2 x y hp
        · intro hy
          obtain ⟨n, hp⟩ := (h.limit (e,x,y)).mp hy
          exact (hn n).2.1 x y hp
      · exact ⟨0, fun h => (hj h).elim⟩
    choose b hb using hb
    refine (Set.finite_le_nat ((Finset.range e).sup b)).subset ?_
    rintro n ⟨s, hs⟩
    change n ≤ _
    by_cases hn : n = 0
    · simp [hn]
    cases s with
    | zero => simp [Vs, hn] at hs
    | succ s =>
      obtain ⟨_, _, j, hj, h₁, h₂⟩ := (mem_Vs_succ.mp hs).resolve_left hn
      apply le_trans _ (Finset.le_sup (f := b) (Finset.mem_range.mpr hj))
      by_contra! hlt
      exact hb j hj ⟨fun x y hp =>
        seen (rowLE_iff.mp h₁ x y (h.mono hlt.le _ hp)), fun x y hp =>
        seen (rowLE_iff.mp h₂ x y (h.mono hlt.le _ hp))⟩

/-- This is the form used in the even intervals, where e is the final middle index. -/
theorem mem_MIN_iff_bounded (h : Presents g φ) (e : ℕ) :
    e ∈ MIN φ ↔ ∃ b, ∀ s, (Vs g e s).length ≤ b := by
  rw [← finite_V_iff_mem_MIN h]
  exact finite_iff_bounded (Vs_nodup g e) (fun _ _ => Vs_mono h.mono e) (fun _ => Iff.rfl)

/-- Apply uniform_index to V_uniformly_ce. Acceptability is unnecessary. -/
theorem MIN_oneOne_FIN (hφ : Partrec₂ φ) : OneOneReducible (· ∈ MIN φ) (· ∈ FIN) := by
  obtain ⟨g, hg, h⟩ := exists_presentation hφ
  obtain ⟨f, hf, hi, he⟩ := uniform_index (V_uniformly_ce hg)
  refine ⟨f, hf.to_comp, hi, fun e => ?_⟩
  change e ∈ MIN φ ↔ (W (f e)).Finite
  rw [he, finite_V_iff_mem_MIN h]

end MinimalIndices
