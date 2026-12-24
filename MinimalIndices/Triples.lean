module
public import MinimalIndices.Background

/-! # Intervals and the history of triples

The history H n 0, H n 1, … can repeat its initial triple until interval n
becomes active. The decoder needs only the final value to appear and the
left endpoint to identify the triple uniquely. The graph construction also
records intermediate choices made in the same stage. -/

@[expose] public section
namespace MinimalIndices

abbrev Triple := ℕ × ℕ × ℕ

def Triple.Valid (lo hi : ℕ) (t : Triple) : Prop :=
  lo ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < hi

/-- B restricted to [lo,hi) is the interval [a,b). -/
def Block (B : Set ℕ) (lo hi a b : ℕ) : Prop :=
  ∀ x, lo ≤ x → x < hi → (x ∈ B ↔ a ≤ x ∧ x < b)

def Shape (p : ℕ → ℕ) (T : ℕ → Triple) (B : Set ℕ) : Prop :=
  ∀ n, Block B (p n) (p (n+1)) (T n).1 (T n).2.1 ∨
       Block B (p n) (p (n+1)) (T n).1 (T n).2.2

def OddCoding (T : ℕ → Triple) (A B : Set ℕ) : Prop :=
  ∀ m, (T (2*m+1)).2.1 ∈ B ↔ m ∈ A

abbrev History := ℕ → ℕ → Triple

structure Leftward (p : ℕ → ℕ) (H : History) : Prop where
  valid : ∀ n s, Triple.Valid (p n) (p (n+1)) (H n s)
  step : ∀ n s, H n (s+1) = H n s ∨ (H n (s+1)).2.2 < (H n s).1

def Settles (H : History) (T : ℕ → Triple) : Prop :=
  ∀ n, ∃ s, ∀ t ≥ s, H n t = T n

variable {p : ℕ → ℕ} {H : History} {T : ℕ → Triple} {B : Set ℕ}

theorem Leftward.later (h : Leftward p H) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    H n j = H n i ∨ (H n j).2.2 < (H n i).1 := by
  induction j, hij using Nat.le_induction with
  | base => exact .inl rfl
  | succ j _ ih =>
    rcases h.step n j with he | hl
    · rwa [he]
    right
    rcases ih with he | hi
    · rwa [← he]
    · obtain ⟨_, hab, hbc, _⟩ := h.valid n j
      omega

/-- The same left endpoint cannot be associated with two different middles,
even if a triple survives unchanged through many observations. -/
theorem Leftward.unique (h : Leftward p H) (n i j : ℕ)
    (he : (H n i).1 = (H n j).1) : H n i = H n j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i he.symm (by omega)).symm
  rcases h.later n hij with e | lt
  · exact e.symm
  obtain ⟨_, hab, hbc, _⟩ := h.valid n j
  omega

/-- Choose the least *attained* left endpoint. No effective bound on the
stage of its first appearance is used here or in the reduction. -/
theorem Leftward.stabilizes (h : Leftward p H) : ∃ T, Settles H T := by
  classical
  have stable (n : ℕ) : ∃ t : Triple, ∃ s, ∀ j ≥ s, H n j = t := by
    have hex : ∃ a, ∃ s, (H n s).1 = a := ⟨_, 0, rfl⟩
    obtain ⟨s, hs⟩ := Nat.find_spec hex
    refine ⟨H n s, s, fun j hj => ?_⟩
    rcases h.later n hj with eq | lt
    · exact eq
    have hmin := Nat.find_min' hex (m := (H n j).1) ⟨j, rfl⟩
    obtain ⟨_, hab, hbc, _⟩ := h.valid n j
    omega
  exact ⟨fun n => (stable n).choose, fun n => (stable n).choose_spec⟩

theorem Settles.valid (ht : Settles H T) (h : Leftward p H) (n : ℕ) :
    Triple.Valid (p n) (p (n+1)) (T n) := by
  obtain ⟨s, hs⟩ := ht n
  rw [← hs s le_rfl]
  exact h.valid n s

theorem Shape.first (h : Shape p T B) (n : ℕ)
    (hv : Triple.Valid (p n) (p (n+1)) (T n)) :
    (T n).1 ∈ B ∧ ∀ x, p n ≤ x → x < (T n).1 → x ∉ B := by
  obtain ⟨ha, hab, hbc, hc⟩ := hv
  rcases h n with hb | hb <;>
    exact ⟨(hb _ ha (by omega)).mpr ⟨le_rfl, by omega⟩,
      fun x hx hlt hmem => (not_le.mpr hlt) ((hb x hx (by omega)).mp hmem).1⟩

end MinimalIndices
