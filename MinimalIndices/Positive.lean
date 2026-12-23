module
public import MinimalIndices.Reductions

/-! # An acceptable numbering with tt-complete minimal indices

We prove the positive existence result of Kinber (§6) by giving a numbering
directly. Each i has a constant row and a partial copy whose domain records
the size of W at the first coordinate of i. The diagonal slots in a third
column carry the reference numbering.

For i = ⟨n,j⟩ with j ≤ n there are n+1 different tags, but at most n earlier
reference rows. At least one of the partial copies is minimal exactly when W n is finite.
This construction is independent of the priority argument in §3.
-/

@[expose] public section
namespace MinimalIndices
namespace Positive

def partialCopy (i x : ℕ) : Part ℕ :=
  (Nat.rfind fun s => Part.some (decide (x ≤ (Ws i.unpair.1 s).length))).map fun _ => i

private theorem partialCopy_pr : Partrec₂ partialCopy := by
  have hp : Primrec₂ fun (p : ℕ × ℕ) s =>
      decide (p.2 ≤ (Ws p.1.unpair.1 s).length) :=
    (Primrec.nat_le.comp (Primrec.snd.comp .fst)
      (Primrec.list_length.comp (Ws_primrec.comp
        (LIS.Code.size_pr.comp (.comp .fst .fst)) .snd))).decide
  exact (Partrec.rfind hp.to_comp.partrec₂).map (g := fun (p : ℕ × ℕ) (_ : ℕ) => p.1)
    (Computable.fst.comp .fst)

private theorem copy_mem (i x y : ℕ) :
    y ∈ partialCopy i x ↔ y = i ∧ ∃ s, x ≤ (Ws i.unpair.1 s).length := by
  rw [partialCopy, Part.mem_map_iff]
  simp only [exists_and_right, ← Part.dom_iff_mem]
  rw [and_comm, eq_comm (a := i)]
  refine and_congr_right fun _ => Nat.rfind_dom.trans ?_
  simp

private theorem copy_zero (i : ℕ) : i ∈ partialCopy i 0 :=
  (copy_mem _ _ _).mpr ⟨rfl, 0, Nat.zero_le _⟩

/-- The reference program m occurs at index 3⟨m,m⟩+2. Other positions
in the third column repeat the corresponding constant function. -/
def numbering : Numbering := fun t x =>
  let i := t / 3
  if t % 3 = 1 then partialCopy i x
  else if t % 3 = 2 ∧ i.unpair.1 = i.unpair.2 then θ i.unpair.1 x
  else Part.some i

theorem acceptable : Acceptable numbering := by
  have hn : Partrec₂ numbering := by
    have hi : Primrec fun p : ℕ × ℕ => p.1 / 3 :=
      Primrec.nat_div.comp .fst (.const 3)
    have hr : Primrec fun p : ℕ × ℕ => p.1 % 3 :=
      Primrec.nat_mod.comp .fst (.const 3)
    have hdiag := (Primrec.eq.comp hr (.const 2)).and
      (Primrec.eq.comp (LIS.Code.size_pr.comp hi) (LIS.Code.bits_pr.comp hi))
    refine (Partrec.cond (Primrec.eq.comp hr (.const 1)).decide.to_comp
      (partialCopy_pr.comp hi.to_comp .snd)
      (Partrec.cond hdiag.decide.to_comp
        (acceptable_θ.1.comp (LIS.Code.size_pr.comp hi).to_comp .snd)
        hi.to_comp.partrec)).of_eq ?_
    intro p
    simp only [numbering, Bool.cond_eq_ite, LIS.Code.size, LIS.Code.bits, decide_eq_true_eq]
    split_ifs <;> simp_all
  apply (acceptable_iff_translates_θ hn).mpr
  refine ⟨fun m => 3 * Nat.pair m m + 2,
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 3)
      (Primrec₂.natPair.comp .id .id)) (.const 2)).to_comp, fun m => ?_⟩
  funext x
  simp [numbering, Nat.unpair_pair, show (3 * Nat.pair m m + 2) / 3 = Nat.pair m m by omega]

private theorem first (i : ℕ) : numbering (3*i) = fun _ => Part.some i := by
  funext x
  simp [numbering]

private theorem second (i : ℕ) : numbering (3*i+1) = partialCopy i := by
  funext x
  simp [numbering, show (3*i+1)/3 = i by omega]

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (k : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  refine le_trans (b := Nat.pair c b) ?_ ?_
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left _ h).le
  · rcases k.eq_or_lt with rfl | k
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right _ k).le

/-- Pick a tag absent from all convergent values at zero of earlier
reference programs. No effective choice of this particular tag is needed. -/
private theorem fresh (n : ℕ) :
    ∃ j ≤ n, ∀ m < n, Nat.pair n j ∉ θ m 0 := by
  classical
  let seen := fun m => if h : (θ m 0).Dom then ((θ m 0).get h).unpair.2 else 0
  have h : ¬ Finset.range (n+1) ⊆ (Finset.range n).image seen := by
    intro hsub
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at this
  obtain ⟨j, hj, hmiss⟩ := Finset.not_subset.mp h
  refine ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), fun m hm hhit => hmiss ?_⟩
  refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, ?_⟩
  have hdom := Part.dom_iff_mem.mpr ⟨_, hhit⟩
  simp [seen, hdom, Part.mem_unique (Part.get_mem hdom) hhit, Nat.unpair_pair]

def query (n j : ℕ) := 3 * Nat.pair n j + 1

theorem code_FIN (n : ℕ) : n ∈ FIN ↔ ∃ j ≤ n, query n j ∈ MIN numbering := by
  constructor
  · intro hn
    obtain ⟨j, hj, avoid⟩ := fresh n
    obtain ⟨b, hb⟩ := (mem_FIN_iff n).mp hn
    let i := Nat.pair n j
    have small : ∀ s, (Ws i.unpair.1 s).length ≤ b := by
      simpa only [i, Nat.unpair_pair] using hb
    refine ⟨j, hj, fun t ht he => ?_⟩
    change t < 3*i+1 at ht
    change numbering t = numbering (3*i+1) at he
    rw [second] at he
    have hit : i ∈ numbering t 0 := he.symm ▸ copy_zero i
    have gap : i ∉ numbering t (b+1) := by
      rw [he, copy_mem]
      rintro ⟨_, s, hs⟩
      exact Nat.not_succ_le_self _ (hs.trans (small s))
    let q := t / 3
    by_cases h1 : t % 3 = 1
    · have hit' : i ∈ partialCopy q 0 := by simpa [numbering, h1] using hit
      have : i = q := ((copy_mem _ _ _).mp hit').1
      unfold q at this
      omega
    by_cases h2 : t % 3 = 2 ∧ q.unpair.1 = q.unpair.2
    · have earlier : q.unpair.1 < n := by
        by_contra! hle
        have hle' : i ≤ q := by
          have heq := pair_mono hle (hj.trans (hle.trans h2.2.le))
          rwa [Nat.pair_unpair] at heq
        have := h2.1
        unfold q at hle'
        omega
      apply avoid _ earlier
      simpa only [numbering, q, ite_eq_right h1, ite_eq_left h2] using hit
    · have eq : numbering t = fun _ => Part.some q := by
        funext x
        exact (ite_eq_right h1).trans (ite_eq_right h2)
      rw [eq] at gap hit
      exact gap hit
  · rintro ⟨j, _, hj⟩
    by_contra hn
    have hinf := mt (mem_FIN_iff n).mpr hn
    push Not at hinf
    let i := Nat.pair n j
    apply hj (3*i) (Nat.lt_succ_self _)
    change numbering (3*i) = numbering (3*i+1)
    rw [first, second]
    funext x
    symm
    apply Part.eq_some_iff.mpr
    obtain ⟨s,hs⟩ := hinf x
    exact (copy_mem _ _ _).mpr ⟨rfl, s, by simpa only [i, Nat.unpair_pair] using hs.le⟩

theorem reduction : FIN ≤ᵗᵗ MIN numbering := by
  have hq : Primrec₂ query := Primrec.succ.comp
    (Primrec.nat_mul.comp (.const 3) Primrec₂.natPair)
  refine ⟨fun n => query n n + 1, (Primrec.succ.comp (hq.comp .id .id)).to_comp,
    fun n σ => (List.range (n+1)).any fun j => σ.getD (query n j) false,
    Primrec₂.to_comp ?_, fun n => ?_⟩
  · exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp .fst))
      ((Primrec.list_getD false).comp (.comp .snd .fst) (hq.comp (.comp .fst .fst) .snd))
  · apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, ← Set.mem_iff_boolIndicator, code_FIN]
    refine exists_congr fun j => ?_
    rw [List.mem_range, Nat.lt_succ_iff]
    apply and_congr_right
    intro hj
    have h := pair_mono (le_refl n) hj
    have bound : query n j < query n n + 1 := by unfold query; omega
    rw [getD_bits _ bound, Set.mem_iff_boolIndicator]

end Positive
end MinimalIndices
