module
public import MinimalIndices.Agreement
public import Mathlib.Data.Set.BoolIndicator
public import LatticeInitialSegments.TotalityDegree

/-! # Relative enumerability and completeness of FIN -/

@[expose] public section
namespace MinimalIndices

variable {φ : Numbering} {A B : Set ℕ}

/-! ## The jump and FIN

All public reducibilities here relate sets. Only the interface with
LatticeInitialSegments (LIS) uses sequences of natural numbers.
We feed in the ordinary characteristic function. LIS.Post.jump itself
returns 0 for a positive answer, so we use its underlying predicate Halt.
-/

noncomputable def χ (A : Set ℕ) : LIS.RealSeq :=
  fun x => if A.boolIndicator x then 1 else 0

abbrev TuringLe (A B : Set ℕ) : Prop :=
  TuringReducible (LIS.oracle (χ A)) (LIS.oracle (χ B))

abbrev CEIn (A B : Set ℕ) : Prop := LIS.Post.CE (χ B) (· ∈ A)

def jump (B : Set ℕ) : Set ℕ := {i | LIS.Post.Halt (χ B) i}

def K' : Set ℕ := jump K

private theorem χ_empty : χ ∅ = LIS.Post.zero := by
  funext i
  simp [χ, Set.boolIndicator, LIS.Post.zero]

theorem ceIn_empty_iff : CEIn A ∅ ↔ CE A := by
  unfold CEIn
  rw [χ_empty]
  constructor
  · rintro ⟨f, hf, he⟩
    have hp : Partrec f := RecursiveIn.partrec_of_const (s := Part.some 0)
      (RecursiveIn.iff_nat.mpr hf)
    exact hp.dom_re.of_eq (fun i => (he i).symm)
  · intro h
    obtain ⟨e, he⟩ := ce_iff_exists_index.mp h
    have hp : Partrec (θ e) := Partrec.nat_iff.mpr (exists_code.mpr ⟨code e, rfl⟩)
    exact ⟨θ e, RecursiveIn.iff_nat.mp hp.recursiveIn, fun i => by rw [← he]; rfl⟩

theorem mem_jump_iff (B : Set ℕ) (i : ℕ) :
    i ∈ jump B ↔ LIS.Post.jump (χ B) i = 0 :=
  (LIS.Post.jump_zero (χ B) i).symm

theorem jump_ceIn (B : Set ℕ) : CEIn (jump B) B :=
  LIS.Post.halt_ce (χ B)

theorem CEIn.index (h : CEIn A B) :
    ∃ e : ℕ, ∀ x, x ∈ A ↔ Nat.pair e x ∈ jump B :=
  LIS.Post.CE.index (X := χ B) (P := (· ∈ A)) h

theorem CEIn.manyOne_jump (h : CEIn A B) : ManyOneReducible (· ∈ A) (· ∈ jump B) := by
  obtain ⟨e, he⟩ := CEIn.index h
  exact ⟨Nat.pair e, (Primrec₂.natPair.comp (.const e) .id).to_comp, he⟩

theorem manyOne_jump (B : Set ℕ) : ManyOneReducible (· ∈ B) (· ∈ jump B) := by
  apply CEIn.manyOne_jump
  have ho : LIS.Post.Rec (χ B) (χ B) := .oracle _ (by simp)
  refine LIS.Post.exists_ce (LIS.Oracle.comp (LIS.Oracle.liftComp LIS.Post.flip_pr.to_comp)
    (LIS.Oracle.comp ho (LIS.Oracle.liftComp LIS.Code.size_pr.to_comp))) ?_
  intro i
  by_cases hi : i ∈ B <;>
    simp [LIS.Code.size, Nat.unpair_pair, χ, Set.boolIndicator, LIS.Post.flipZero, hi]

theorem jump_not_turingLe (B : Set ℕ) : ¬ TuringLe (jump B) B := by
  intro hj
  let D := {e : ℕ | Nat.pair e e ∉ jump B}
  have hD : CEIn D B := by
    have hd : Primrec fun n : ℕ => Nat.pair n.unpair.1 n.unpair.1 :=
      Primrec₂.natPair.comp LIS.Code.size_pr LIS.Code.size_pr
    have hr : LIS.Post.Rec (χ B) (χ (jump B)) := RecursiveIn.iff_nat.mp hj
    apply LIS.Post.exists_ce (LIS.Oracle.comp hr (LIS.Oracle.liftComp hd.to_comp))
    intro i
    by_cases hi : Nat.pair i i ∈ jump B <;>
      simp [D, Nat.unpair_pair, χ, Set.boolIndicator, hi]
  obtain ⟨e, he⟩ := CEIn.index hD
  exact iff_not_self (he e).symm

/-- Only the second level of the arithmetical hierarchy is needed. -/
abbrev Sigma02 (A : Set ℕ) : Prop := LIS.Post.Sigma2 LIS.Post.zero (· ∈ A)

theorem post_at_zero (A : Set ℕ) :
    LIS.Post.CE (LIS.Post.jump LIS.Post.zero) (· ∈ A) ↔ Sigma02 A :=
  LIS.Post.relative_post (X := LIS.Post.zero) (P := (· ∈ A))

/-- Change the oracle of a semidecision using a single reduction. -/
private theorem changeOracle {X Y : LIS.RealSeq} {P : ℕ → Prop}
    (h : LIS.Post.CE X P) (hxy : LIS.Post.Rec Y X) : LIS.Post.CE Y P := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf.subst ?_, he⟩
  intro z hz
  exact (Set.mem_singleton_iff.mp hz).symm ▸ hxy

/-- Transfer from the universal oracle halting set to our diagonal K. -/
theorem ceIn_K_iff_sigma02 : CEIn A K ↔ Sigma02 A := by
  rw [← post_at_zero]
  have hk : ManyOneReducible (· ∈ K) (· ∈ jump ∅) :=
    CEIn.manyOne_jump (ceIn_empty_iff.mpr ce_K)
  have hj := manyOne_K_of_ce (ceIn_empty_iff.mp (jump_ceIn ∅))
  rw [← χ_empty]
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := hk
    apply changeOracle h
    have ho : LIS.Post.Rec (LIS.Post.jump (χ ∅)) (LIS.Post.jump (χ ∅)) :=
      .oracle _ (by simp)
    refine (LIS.Oracle.comp (LIS.Oracle.liftComp LIS.Post.flip_pr.to_comp)
      (LIS.Oracle.comp ho (LIS.Oracle.liftComp hf))).of_eq ?_
    intro i
    have he' : i ∈ K ↔ LIS.Post.Halt (χ ∅) (f i) := he i
    by_cases hi : i ∈ K <;>
      simp [LIS.oracle, LIS.Post.jump, ← he', χ, Set.boolIndicator, LIS.Post.flipZero, hi]
  · intro h
    obtain ⟨f, hf, he⟩ := hj
    apply changeOracle h
    have ho : LIS.Post.Rec (χ K) (χ K) := .oracle _ (by simp)
    refine (LIS.Oracle.comp (LIS.Oracle.liftComp LIS.Post.flip_pr.to_comp)
      (LIS.Oracle.comp ho (LIS.Oracle.liftComp hf))).of_eq ?_
    intro i
    have he' : LIS.Post.Halt (χ ∅) i ↔ f i ∈ K := he i
    by_cases hi : f i ∈ K <;>
      simp [LIS.oracle, LIS.Post.jump, he', χ, Set.boolIndicator, LIS.Post.flipZero, hi]

def nonTotal : Set ℕ := {e | LIS.tot e ≠ 0}

theorem sigma02_reduce_nonTotal (hA : Sigma02 A) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, e ∈ A ↔ f e ∈ nonTotal :=
  LIS.Post.complete hA

/-- Enumerate n once every input below n has halted. -/
theorem nonTotal_manyOne_FIN : ManyOneReducible (· ∈ nonTotal) (· ∈ FIN) := by
  let V := fun e => {n : ℕ | ∀ x < n, x ∈ W e}
  have hV : REPred (fun p : ℕ × ℕ => p.2 ∈ V p.1) := by
    have htest : PrimrecRel (fun (x : ℕ) (p : ℕ × ℕ) => x ∈ Ws p.1 p.2) :=
      Enumeration.mem_pr.comp .fst (Ws_primrec.comp (.comp .fst .snd) (.comp .snd .snd))
    have hp : PrimrecPred fun p : (ℕ × ℕ) × ℕ =>
        ∀ x ∈ List.range p.1.2, x ∈ Ws p.1.1 p.2 :=
      htest.forall_mem_list.comp (Primrec.list_range.comp (.comp .snd .fst))
        ((Primrec.fst.comp .fst).pair .snd)
    obtain ⟨d, hd⟩ := hp.computablePred
    refine (Partrec.rfind hd.partrec.to₂).dom_re.of_eq ?_
    rintro ⟨e,n⟩
    refine Nat.rfind_dom.trans ?_
    simp
    constructor
    · rintro ⟨s, hs⟩ x hx
      exact (mem_W_iff e x).mpr ⟨s, hs x hx⟩
    · intro hn
      obtain ⟨s, hs⟩ := common_stage (s := Ws e) (fun _ _ => Ws_mono e)
        (mem_W_iff e) (Finset.range n) (fun x hx => hn x (Finset.mem_range.mp hx))
      exact ⟨s, fun x hx => hs x (Finset.mem_range.mpr hx)⟩
  obtain ⟨f, hf, _, he⟩ := uniform_index hV
  refine ⟨f, hf.to_comp, fun e => ?_⟩
  change LIS.tot e ≠ 0 ↔ (W (f e)).Finite
  rw [he]
  have ht : LIS.tot e = 0 ↔ ∀ x, x ∈ W e := by
    change LIS.tot e = 0 ↔ ∀ x, ((Denumerable.ofNat LIS.Program e).eval x).Dom
    simp [LIS.tot]
  rw [Ne, ht]
  constructor
  · intro h
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact (Set.finite_le_nat x).subset fun n hn => le_of_not_gt (fun hxn => hx (hn x hxn))
  · intro h hall
    exact (Set.infinite_univ (α := ℕ)) (h.subset fun n _ x _ => hall x)

theorem sigma02_FIN : Sigma02 FIN := by
  let test := fun p : ℕ =>
    if (Ws p.unpair.1 p.unpair.2.unpair.2).length ≤ p.unpair.2.unpair.1 then 0 else 1
  have hp : Primrec test := Primrec.ite
    (Primrec.nat_le.comp (Primrec.list_length.comp
      (Ws_primrec.comp LIS.Code.size_pr (LIS.Code.bits_pr.comp LIS.Code.bits_pr)))
      (LIS.Code.size_pr.comp LIS.Code.bits_pr)) (.const _) (.const _)
  refine ⟨test, LIS.Oracle.liftComp hp.to_comp, fun e => ?_⟩
  simp [test, Nat.unpair_pair, mem_FIN_iff]

/-- The two directions are used separately in Theorem 3.1. -/
theorem FIN_manyOneEquiv_K' : ManyOneEquiv (· ∈ FIN) (· ∈ K') := by
  refine ⟨CEIn.manyOne_jump (ceIn_K_iff_sigma02.mpr sigma02_FIN), ?_⟩
  obtain ⟨f, hf, he⟩ := sigma02_reduce_nonTotal
    (ceIn_K_iff_sigma02.mp (jump_ceIn K))
  exact ManyOneReducible.trans (q := (· ∈ nonTotal)) ⟨f, hf.to_comp, he⟩ nonTotal_manyOne_FIN

theorem MIN_manyOne_K' (hφ : Partrec₂ φ) : ManyOneReducible (· ∈ MIN φ) (· ∈ K') := by
  exact (MIN_oneOne_FIN hφ).to_many_one.trans FIN_manyOneEquiv_K'.1

end MinimalIndices
