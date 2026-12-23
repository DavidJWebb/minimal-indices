module
public import MinimalIndices.Tables

/-! # Interval endpoints and the reserve for future changes

An interval starts with room for one triple and 2n+2 replacements.
A replacement may require another Ramsey thinning. All bounds stay symbolic. -/

@[expose] public section
namespace MinimalIndices

namespace Rows

theorem pow_pr : Primrec₂ (fun a b : ℕ => a^b) := by
  have hs : Primrec₂ (fun a : ℕ => fun v : ℕ × ℕ => v.2 * a) :=
    Primrec.nat_mul.comp (.comp .snd .snd) .fst
  refine (Primrec.nat_rec (.const 1) hs).of_eq ?_
  intro a b
  induction b with
  | zero => simp
  | succ b ih => simp [ih, pow_succ]

theorem bound_pr {α : Type} [Primcodable α] {l q k : α → ℕ}
    (hl : Primrec l) (hq : Primrec q) (hk : Primrec k) :
    Primrec (fun a => bound (l a) (q a) (k a)) := by
  have hc : Primrec fun a => colors (l a) (q a) :=
    pow_pr.comp (.const 2) (Primrec.nat_mul.comp hq (pow_pr.comp (.const 2) hl))
  exact pow_pr.comp hc (Primrec.nat_mul.comp hc (Primrec.nat_sub.comp hk (.const 1)))

theorem bound_mono {p q r k : ℕ} (h : q ≤ r) : bound p q k ≤ bound p r k := by
  have hc : colors p q ≤ colors p r :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
  exact (Nat.pow_le_pow_left hc _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.mul_le_mul_right _ hc))

theorem le_bound (p k : ℕ) {q : ℕ} (hq : 0 < q) : k ≤ bound p q k := by
  have hc : 1 < colors p q := Nat.one_lt_two_pow (Nat.mul_pos hq (Nat.two_pow_pos p)).ne'
  have hg := Nat.lt_pow_self (n := k-1) hc
  have hl : (colors p q)^(k-1) ≤ bound p q k :=
    Nat.pow_le_pow_right (by omega : 0 < colors p q) (Nat.le_mul_of_pos_left _ (by omega))
  omega

end Rows

def width (p : ℕ) : ℕ → ℕ
  | 0 => 3
  | r+1 => 3 + Rows.bound p (p+1) (width p r)

def budget (n : ℕ) : ℕ := 2*n+2

def endpoint : ℕ → ℕ
  | 0 => 2
  | n+1 => endpoint n + width (endpoint n) (budget n)

theorem width_pr : Primrec₂ width := by
  have hs : Primrec₂ (fun p : ℕ => fun v : ℕ × ℕ => 3 + Rows.bound p (p+1) v.2) :=
    Primrec.nat_add.comp (.const 3)
      (Rows.bound_pr .fst (Primrec.succ.comp .fst) (.comp .snd .snd))
  refine (Primrec.nat_rec (.const 3) hs).of_eq ?_
  intro p r
  induction r with
  | zero => rfl
  | succ r ih => simp only [ih, width]

theorem budget_pr : Primrec budget :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 2)

theorem endpoint_pr : Primrec endpoint := by
  have hs : Primrec₂ (fun n p => p + width p (budget n)) :=
    Primrec.nat_add.comp .snd (width_pr.comp .snd (budget_pr.comp .fst))
  refine (Primrec.nat_rec₁ 2 hs).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, endpoint]

theorem width_ge_three (p r : ℕ) : 3 ≤ width p r := by
  cases r <;> simp [width]

theorem endpoint_gap (n : ℕ) : endpoint n + 3 ≤ endpoint (n+1) := by
  rw [endpoint]
  exact Nat.add_le_add_left (width_ge_three ..) _

theorem endpoint_strict : StrictMono endpoint :=
  strictMono_nat_of_lt_succ fun n => by have := endpoint_gap n; omega

theorem le_endpoint (n : ℕ) : n ≤ endpoint n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := endpoint_gap n; omega

/-- The new pool is stored in decreasing order. Its first three entries
are c, b, a in that order. -/
def pool (n : ℕ) : List ℕ :=
  (List.range (width (endpoint n) (budget n))).reverse.map (endpoint n + ·)

theorem pool_pr : Primrec pool :=
  Primrec.list_map (Primrec.list_reverse.comp (Primrec.list_range.comp
    (width_pr.comp endpoint_pr budget_pr))) (Primrec.nat_add.comp (endpoint_pr.comp .fst) .snd)

theorem pool_desc (n : ℕ) : (pool n).Pairwise (· > ·) := by
  rw [pool, List.pairwise_map, List.pairwise_reverse]
  simpa using (List.pairwise_lt_range (n := width (endpoint n) (budget n)))

@[simp] theorem pool_length (n : ℕ) : (pool n).length = width (endpoint n) (budget n) := by
  simp [pool]

@[simp] theorem mem_pool {n x : ℕ} : x ∈ pool n ↔ endpoint n ≤ x ∧ x < endpoint (n+1) := by
  simp only [pool, List.mem_map, List.mem_reverse, List.mem_range]
  rw [endpoint]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - endpoint n, by omega, by omega⟩

def top (S : List ℕ) : Triple := (S.getD 2 0, S.getD 1 0, S.getD 0 0)

theorem top_pr : Primrec top :=
  ((Primrec.list_getD 0).comp .id (.const 2)).pair
    (((Primrec.list_getD 0).comp .id (.const 1)).pair
      ((Primrec.list_getD 0).comp .id (.const 0)))

theorem top_spec {n : ℕ} {S : List ℕ} (hs : List.Sublist S (pool n)) (hl : 3 ≤ S.length) :
    Triple.Valid (endpoint n) (endpoint (n+1)) (top S) ∧
    (top S).1 ∈ S ∧ (top S).2.1 ∈ S ∧ (top S).2.2 ∈ S ∧
    ∀ x ∈ S.drop 3, x < (top S).1 := by
  have hd := (pool_desc n).sublist hs
  match S with
  | c :: b :: a :: rest =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hd
    have ha := mem_pool.mp (hs.subset (show a ∈ c :: b :: a :: rest by simp))
    have hc := mem_pool.mp (hs.subset (show c ∈ c :: b :: a :: rest by simp))
    exact ⟨⟨ha.1, hd.2.1.1, hd.1.1, hc.2⟩, by simp [top], by simp [top], by simp [top],
      hd.2.2.1⟩
  | [] | [_] | [_, _] => simp at hl

/-- The reserve survives a choice and then a thinning for any e ≤ n. -/
theorem thin_reserve {n e r : ℕ} {S : List ℕ} {F : Rows}
    (he : e ≤ n) (hF : Rows.Sized (endpoint (n+1)) (endpoint e + 1) F)
    (hs : List.Sublist S (pool n)) (hl : width (endpoint n) (r+1) ≤ S.length) :
    width (endpoint n) r ≤
      (Rows.thin (endpoint n) (endpoint (n+1)) F (S.drop 3)).length := by
  apply Rows.thin_length hF (by omega) ((show 1 ≤ 3 by decide).trans (width_ge_three ..))
  have hn : (S.drop 3).Nodup := ((pool_desc n).sublist hs).nodup.drop
  rw [List.toFinset_card_of_nodup hn, List.length_drop]
  refine (Rows.bound_mono (Nat.add_le_add_right (endpoint_strict.monotone he) 1)).trans ?_
  rw [width] at hl
  omega

end MinimalIndices
