module
public import MinimalIndices.Triples

/-! # Recovering FIN from minimal indices

The machine receives a prefix and searches the computable history of the
odd interval. It has no access to the limiting triples or a settling time. -/

@[expose] public section
namespace MinimalIndices

namespace Recovery

/-- Does a mark the first 1 in σ at or above lo? -/
def firstOne (lo : ℕ) (σ : List Bool) (a : ℕ) : Bool :=
  decide (lo ≤ a) && σ.getD a false &&
    (List.range a).all (fun x => decide (x < lo) || !(σ.getD x false))

theorem firstOne_pr : Primrec (fun v : ℕ × List Bool × ℕ => firstOne v.1 v.2.1 v.2.2) := by
  have hσ : Primrec (fun v : ℕ × List Bool × ℕ => v.2.1) := .comp .fst .snd
  have ha : Primrec (fun v : ℕ × List Bool × ℕ => v.2.2) := .comp .snd .snd
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.nat_le.comp .fst ha).decide
      ((Primrec.list_getD false).comp hσ ha))
    (Primrec.list_all (Primrec.list_range.comp ha)
      (Primrec.or.comp (Primrec.nat_lt.comp .snd (.comp .fst .fst)).decide
        (Primrec.not.comp ((Primrec.list_getD false).comp (hσ.comp .fst) .snd))))

theorem firstOne_bits (B : Set ℕ) {lo a u : ℕ} (hu : a < u) :
    firstOne lo (bits B u) a ↔
      lo ≤ a ∧ a ∈ B ∧ ∀ x, lo ≤ x → x < a → x ∉ B := by
  simp only [firstOne, Bool.and_eq_true, decide_eq_true_eq, getD_bits B hu,
    ← Set.mem_iff_boolIndicator, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨fun ⟨⟨hl, hm⟩, h⟩ => ⟨hl, hm, fun x hx hlt => ?_⟩,
    fun ⟨hl, hm, h⟩ => ⟨⟨hl, hm⟩, fun x hlt => ?_⟩⟩
  · have hz := (h x hlt).resolve_left (not_lt.mpr hx)
    rwa [getD_bits B (hlt.trans hu), ← Set.notMem_iff_boolIndicator] at hz
  · by_cases hx : x < lo
    · exact .inl hx
    right
    rw [getD_bits B (hlt.trans hu), ← Set.notMem_iff_boolIndicator]
    exact h x (le_of_not_gt hx) hlt

def trial (lo : ℕ) (σ : List Bool) (t : Triple) : Option Bool :=
  bif firstOne lo σ t.1 then some (σ.getD t.2.1 false) else none

theorem trial_pr : Primrec (fun v : ℕ × List Bool × Triple => trial v.1 v.2.1 v.2.2) := by
  have hσ : Primrec (fun v : ℕ × List Bool × Triple => v.2.1) := .comp .fst .snd
  have ht : Primrec (fun v : ℕ × List Bool × Triple => v.2.2) := .comp .snd .snd
  exact Primrec.cond (firstOne_pr.comp (Primrec.fst.pair (hσ.pair (Primrec.fst.comp ht))))
    (Primrec.option_some.comp ((Primrec.list_getD false).comp hσ
      (Primrec.fst.comp (Primrec.snd.comp ht)))) (.const none)

def decode (p : ℕ → ℕ) (H : History) (m : ℕ) (σ : List Bool) : Part Bool :=
  Nat.rfindOpt fun s => trial (p (2*m+1)) σ (H (2*m+1) s)

theorem odd_pr : Primrec (fun m : ℕ => 2*m+1) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 1)

theorem trials_computable {p : ℕ → ℕ} {H : History}
    (hp : Computable p) (hh : Computable₂ H) :
    Computable₂ (fun z : ℕ × List Bool => fun s =>
      trial (p (2*z.1+1)) z.2 (H (2*z.1+1) s)) := by
  have hn : Computable (fun z : (ℕ × List Bool) × ℕ => 2*z.1.1+1) :=
    odd_pr.to_comp.comp (Computable.fst.comp .fst)
  have ht : Computable (fun z : (ℕ × List Bool) × ℕ => H (2*z.1.1+1) z.2) :=
    hh.comp hn .snd
  have hσ : Computable (fun z : (ℕ × List Bool) × ℕ => z.1.2) := .comp .snd .fst
  unfold Computable₂
  refine (trial_pr.to_comp.comp ((hp.comp hn).pair (hσ.pair ht))).of_eq ?_
  intro z
  rfl

theorem decode_partrec {p : ℕ → ℕ} {H : History}
    (hp : Computable p) (hh : Computable₂ H) : Partrec₂ (decode p H) := by
  unfold Partrec₂ decode
  exact Partrec.rfindOpt (trials_computable hp hh)

variable {p : ℕ → ℕ} {H : History} {T : ℕ → Triple} {A B : Set ℕ}

/-- The search may diverge on another oracle. In particular, the empty
oracle never supplies a left endpoint, for any proposed history. -/
theorem empty_diverges (p : ℕ → ℕ) (H : History) (m u : ℕ) :
    ¬ (decode p H m (bits ∅ u)).Dom := by
  rintro hd
  obtain ⟨s, y, hy⟩ := Nat.rfindOpt_dom.mp hd
  have zero (i : ℕ) : (bits ∅ u).getD i false = false := by
    by_cases hi : i < u
    · rw [getD_bits _ hi, ← Set.notMem_iff_boolIndicator]
      simp
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using le_of_not_gt hi :
      (bits ∅ u).length ≤ i)]
  simp only [trial, firstOne, zero, Bool.and_false, Bool.false_and, Bool.cond_false] at hy
  cases hy

/-- On a true prefix, a successful trial identifies the entire final triple. -/
theorem trial_iff (hl : Leftward p H) (ht : Settles H T) (hb : Shape p T B)
    (n s : ℕ) (y : Bool) :
    y ∈ trial (p n) (bits B (p (n+1))) (H n s) ↔
      H n s = T n ∧ y = B.boolIndicator (T n).2.1 := by
  obtain ⟨ha, hab, hbc, hc⟩ := hl.valid n s
  obtain ⟨ha', hab', hbc', hc'⟩ := ht.valid hl n
  obtain ⟨hm, hmin⟩ := hb.first n (ht.valid hl n)
  have test : firstOne (p n) (bits B (p (n+1))) (H n s).1 ↔ H n s = T n := by
    rw [firstOne_bits B (by omega)]
    refine ⟨fun ⟨_, hm', hmin'⟩ => ?_, fun e => by rw [e]; exact ⟨ha', hm, hmin⟩⟩
    have he : (H n s).1 = (T n).1 :=
      le_antisymm (le_of_not_gt fun h => hmin' _ ha' h hm)
        (le_of_not_gt fun h => hmin _ ha h hm')
    obtain ⟨i, hi⟩ := ht n
    exact (hl.unique n s i (by rw [hi i le_rfl, he])).trans (hi i le_rfl)
  simp only [trial, Bool.cond_eq_ite, test]
  split
  · rename_i eq
    rw [eq, getD_bits B (show (T n).2.1 < p (n+1) by omega)]
    simp [eq_comm]
  · rename_i hne
    simp [hne]

theorem decode_correct (hl : Leftward p H) (ht : Settles H T)
    (hb : Shape p T B) (hc : OddCoding T A B) (m : ℕ) :
    A.boolIndicator m ∈ decode p H m (bits B (p (2*m+2))) := by
  obtain ⟨s, hs⟩ := ht (2*m+1)
  have h := trial_iff hl ht hb (2*m+1)
  have hy := (h s _).mpr ⟨hs s le_rfl, rfl⟩
  have hd : (decode p H m (bits B (p (2*m+2)))).Dom :=
    Nat.rfindOpt_dom.mpr ⟨s, _, hy⟩
  obtain ⟨y, hy'⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨t, ht'⟩ := Nat.rfindOpt_spec hy'
  have hey := ((h t y).mp ht').2
  have e : y = A.boolIndicator m := by
    rw [hey, Bool.eq_iff_iff, ← Set.mem_iff_boolIndicator, ← Set.mem_iff_boolIndicator]
    exact hc m
  rw [← e]
  exact hy'

end Recovery

/-- The use is precisely the right endpoint of the coding interval. -/
theorem wtt_of_oddCoding {p : ℕ → ℕ} {H : History} {T : ℕ → Triple} {A B : Set ℕ}
    (hp : Computable p) (hh : Computable₂ H) (hl : Leftward p H)
    (ht : Settles H T) (hb : Shape p T B) (hc : OddCoding T A B) :
    A ≤ʷᵗᵗ B := by
  have hu : Primrec (fun m : ℕ => 2*m+2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 2)
  exact ⟨fun m => p (2*m+2), hp.comp hu.to_comp, Recovery.decode p H,
    Recovery.decode_partrec hp hh, Recovery.decode_correct hl ht hb hc⟩

/-- This leaves the schedule and its realization as the two construction
obligations. Diagonalization must hold for *every* permitted shape. -/
theorem conclude_of_history {p : ℕ → ℕ} {H : History} {T : ℕ → Triple}
    {D : Set ℕ} {φ : Numbering}
    (hp : Computable p) (hh : Computable₂ H) (hl : Leftward p H)
    (ht : Settles H T) (hd : CE D) (hdiag : ∀ B, Shape p T B → ¬ D ≤ᵗᵗ B)
    (hφ : Acceptable φ) (hb : Shape p T (MIN φ)) (hc : OddCoding T FIN (MIN φ)) :
    (¬ K ≤ᵗᵗ MIN φ) ∧ MIN φ ≡ʷᵗᵗ K' :=
  conclude_main hφ hd (hdiag _ hb) (wtt_of_oddCoding hp hh hl ht hb hc)

end MinimalIndices
