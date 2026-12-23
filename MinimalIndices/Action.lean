module
public import MinimalIndices.Endpoints

/-! # The descending pass of one requirement

Pools are indexed by interval. Each one includes the three entries of the
current choice at its head. A replacement first drops these entries, then
thins what remains. The pass returns its new pools in increasing interval
order, starting at the leftmost interval in the pass. -/

@[expose] public section
namespace MinimalIndices

abbrev Pools := List (List ℕ)

def Honors (B : Set ℕ) (n : ℕ) (H : List ℕ) : Prop :=
  ∃ i ∈ H, ∃ j ∈ H, i < j ∧ Block B (endpoint n) (endpoint (n+1)) i j

namespace Action

abbrev Result := Rows × Pools

def step (S : Pools) (n : ℕ) (R : Result) : Result :=
  let H := Rows.thin (endpoint n) (endpoint (n+1)) R.1 ((S.getD n []).drop 3)
  (Rows.common (endpoint n) (endpoint (n+1)) R.1 H, H :: R.2)

/-- The right fold visits l+d-1 first and l last. -/
def pass (l d : ℕ) (S : Pools) (F : Rows) : Result :=
  (List.range' l d).foldr (step S) (F, [])

theorem step_pr {α : Type} [Primcodable α] {s : α → Pools} {n : α → ℕ} {r : α → Result}
    (hs : Primrec s) (hn : Primrec n) (hr : Primrec r) :
    Primrec fun a => step (s a) (n a) (r a) := by
  have hl := endpoint_pr.comp hn
  have hu := endpoint_pr.comp (Primrec.succ.comp hn)
  have hf := Primrec.fst.comp hr
  have hh := Rows.thin_pr hl hu hf
    (Primrec.list_drop.comp (.const 3) ((Primrec.list_getD []).comp hs hn))
  exact (Rows.common_pr hl hu hf hh).pair (Primrec.list_cons.comp hh (.comp .snd hr))

theorem pass_pr {α : Type} [Primcodable α] {l d : α → ℕ} {s : α → Pools} {f : α → Rows}
    (hl : Primrec l) (hd : Primrec d) (hs : Primrec s) (hf : Primrec f) :
    Primrec fun a => pass (l a) (d a) (s a) (f a) := by
  have hi : Primrec fun a => List.range' (l a) (d a) := by
    simp only [List.range'_eq_map_range]
    exact Primrec.list_map (Primrec.list_range.comp hd)
      (Primrec.nat_add.comp (hl.comp .fst) .snd)
  exact Primrec.list_foldr (h := fun a v => step (s a) v.1 v.2)
    hi (hf.pair (.const [])) (step_pr (hs.comp .fst) (.comp .fst .snd) (.comp .snd .snd))

theorem pass_succ (l d : ℕ) (S : Pools) (F : Rows) :
    pass l (d+1) S F = step S l (pass (l+1) d S F) := by
  simp only [pass, List.range'_succ, List.foldr_cons]

variable {e l d : ℕ} {S : Pools} {F : Rows}

structure Spec (e l d : ℕ) (S : Pools) (F : Rows) (R : Result) : Prop where
  sized : Rows.Sized (endpoint l) (endpoint e + 1) R.1
  length : R.2.length = d
  sub : ∀ n, l ≤ n → n < l+d → List.Sublist (R.2.getD (n-l) []) ((S.getD n []).drop 3)
  reserve : ∀ n, l ≤ n → n < l+d → List.Sublist (S.getD n []) (pool n) →
    ∀ r, width (endpoint n) (r+1) ≤ (S.getD n []).length →
      width (endpoint n) r ≤ (R.2.getD (n-l) []).length
  preserves : ∀ B, (∀ n, l ≤ n → n < l+d → Honors B n (R.2.getD (n-l) [])) →
    Rows.eval F (bits B (endpoint (l+d))) = Rows.eval R.1 (bits B (endpoint l))

/-- At interval n the equality holds on every later choice of endpoints
from the retained pool. This includes both possible right endpoints. -/
theorem pass_spec (he : e ≤ l)
    (hF : Rows.Sized (endpoint (l+d)) (endpoint e + 1) F) :
    Spec e l d S F (pass l d S F) := by
  induction d generalizing l with
  | zero =>
    exact ⟨hF, rfl, fun n hn hlt => by omega, fun n hn hlt => by omega, fun _ _ => rfl⟩
  | succ d ih =>
    have add : l + (d+1) = l+1+d := by omega
    rw [add] at hF
    have hr := ih (l := l+1) (by omega) hF
    rw [pass_succ]
    let R := pass (l+1) d S F
    let H := Rows.thin (endpoint l) (endpoint (l+1)) R.1 ((S.getD l []).drop 3)
    change Spec e l (d+1) S F (Rows.common (endpoint l) (endpoint (l+1)) R.1 H, H :: R.2)
    have tail (n : ℕ) (hn : l < n) :
        (H :: R.2).getD (n-l) [] = R.2.getD (n-(l+1)) [] := by
      rw [show n-l = n-(l+1)+1 by omega, List.getD_cons_succ]
    refine ⟨hr.sized.common .., congrArg Nat.succ hr.length, ?_, ?_, ?_⟩
    · intro n hn hlt
      rcases hn.eq_or_lt with rfl | hn
      · rw [Nat.sub_self]
        exact Rows.thin_sublist ..
      rw [tail n hn]
      exact hr.sub n hn (by omega)
    · intro n hn hlt hs r hl
      rcases hn.eq_or_lt with rfl | hn
      · rw [Nat.sub_self]
        exact thin_reserve he hr.sized hs hl
      rw [tail n hn]
      exact hr.reserve n hn (by omega) hs r hl
    · intro B hb
      have head : Honors B l H := by
        simpa only [Nat.sub_self, List.getD_cons_zero] using hb l le_rfl (by omega)
      obtain ⟨i, hi, j, hj, hij, hblock⟩ := head
      have rest : ∀ n, l+1 ≤ n → n < l+1+d → Honors B n (R.2.getD (n-(l+1)) []) := by
        intro n hn hlt
        rw [← tail n hn]
        exact hb n (by omega) (by omega)
      rw [add, hr.preserves B rest]
      change Rows.eval R.1 _ = Rows.eval (Rows.common _ _ R.1 H) _
      rw [← Rows.induced_eq_common hi hj hij, Rows.eval_induced hblock]

/-- One more output bit than there are bits of oracle below the last cut. -/
def vector (e : ℕ) (R : Result) : List Bool := Rows.omitted (endpoint e) R.1

theorem vector_pr : Primrec₂ vector :=
  Rows.omitted_pr.comp (endpoint_pr.comp .fst) (.comp .fst .snd)

theorem Spec.excludes {R : Result} (h : Spec e e d S F R) :
    (vector e R).length = endpoint e + 1 ∧
    ∀ B, (∀ n, e ≤ n → n < e+d → Honors B n (R.2.getD (n-e) [])) →
      vector e R ≠ Rows.eval F (bits B (endpoint (e+d))) := by
  obtain ⟨hlen, hmiss⟩ := Rows.omitted_spec h.sized.1.le
  refine ⟨hlen, fun B hb he => hmiss ?_⟩
  change vector e R ∈ R.1
  rw [he, h.preserves B hb]
  exact Rows.eval_mem h.sized.1 (length_bits ..)

end Action
end MinimalIndices
