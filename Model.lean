import Std

/-!
Orange-tag fragment of the Flowlight Glass Factory narrative.
A trace states the events faced by a worker. Its feasibility is only
a resource claim, never a claim about actual survival or event frequency.
-/
namespace Glass

inductive Op where
  | check (k : Nat)
  | spend (n : Nat)
  | gain (n : Nat)
  | retain (h : Nat)
  deriving Repr, DecidableEq

open Op

/-- After a discard order, any legal number of tags may be retained.
    A cap of zero means discard everything. No debt is allowed. -/
def Feasible (s : Nat) : List Op → Prop
  | [] => True
  | .check k :: xs => k ≤ s ∧ Feasible s xs
  | .spend n :: xs => n ≤ s ∧ Feasible (s - n) xs
  | .gain n :: xs => Feasible (s + n) xs
  | .retain h :: xs => ∃ y, y ≤ s ∧ y ≤ h ∧ Feasible y xs

/-- Backward analysis. none means that no finite initial stock suffices. -/
def need : List Op → Option Nat
  | [] => some 0
  | .check k :: xs => (need xs).map (max k)
  | .spend n :: xs => (need xs).map (n + ·)
  | .gain n :: xs => (need xs).map (· - n)
  | .retain h :: xs => (need xs).bind fun d => if d ≤ h then some d else none

def Meets (s : Nat) : Option Nat → Prop
  | none => False
  | some d => d ≤ s

theorem exact_need (s : Nat) (xs : List Op) :
    Feasible s xs ↔ Meets s (need xs) := by
  induction xs generalizing s with
  | nil => simp [Feasible, need, Meets]
  | cons x xs ih =>
    cases x with
    | check k | spend k | gain k =>
      cases hd : need xs <;> simp [Feasible, need, ih, hd, Meets] <;> omega
    | retain h =>
      simp only [Feasible, ih, need]
      cases need xs with
      | none => simp [Meets]
      | some d =>
        simp only [Option.bind_some, Meets]
        by_cases hd : d ≤ h
        · simp only [ite_eq_left hd]
          exact ⟨fun ⟨_, ys, _, dy⟩ => Nat.le_trans dy ys, fun ds => ⟨d, ds, hd, (Nat.le_refl _)⟩⟩
        · simp only [ite_eq_right hd]
          exact ⟨fun ⟨_, _, yh, dy⟩ => hd (Nat.le_trans dy yh), False.elim⟩

theorem impossible_iff (xs : List Op) :
    need xs = none ↔ ∀ s, ¬ Feasible s xs := by
  simp only [exact_need]
  cases need xs with
  | none => simp [Meets]
  | some d => simp [Meets]; exact ⟨d, (Nat.le_refl _)⟩

theorem threshold (xs : List Op) (d : Nat) (h : need xs = some d) (s : Nat) :
    Feasible s xs ↔ d ≤ s := by rw [exact_need, h, Meets]

/-- A single causal strategy, even if future events are unknown. -/
def greedy (s : Nat) : List Op → Bool
  | [] => true
  | .check k :: xs => decide (k ≤ s) && greedy s xs
  | .spend k :: xs => decide (k ≤ s) && greedy (s - k) xs
  | .gain k :: xs => greedy (s + k) xs
  | .retain h :: xs => greedy (min s h) xs

theorem monotone_stock (xs : List Op) {s t : Nat} (st : s ≤ t)
    (ok : Feasible s xs) : Feasible t xs := by
  rw [exact_need] at ok ⊢
  cases hd : need xs <;> simp [hd, Meets] at ok ⊢ <;> omega

theorem greedy_iff (s : Nat) (xs : List Op) :
    greedy s xs = true ↔ Feasible s xs := by
  induction xs generalizing s with
  | nil => simp [Feasible, greedy]
  | cons x xs ih =>
    cases x with
    | check k | spend k | gain k => simp [greedy, Feasible, ih]
    | retain h =>
      rw [greedy, ih, Feasible]
      exact ⟨fun ok => ⟨_, Nat.min_le_left _ _, Nat.min_le_right _ _, ok⟩,
        fun ⟨_, ys, yh, ok⟩ => monotone_stock xs (Nat.le_min.mpr ⟨ys, yh⟩) ok⟩

theorem uniform_strategy (T : List Op → Prop) (s : Nat) :
    (∀ xs, T xs → Feasible s xs) ↔ ∀ xs, T xs → greedy s xs = true := by
  simp only [greedy_iff]

/-- W6 entry check, W8 discard, possible guaranteed replacement, W9 fallback.
    lost = true means no exit was found by the five-minute check.
    k = 1 is a nonempty use; k = 0 permits an empty action. -/
def route (h b k : Nat) (lost : Bool) : List Op :=
  [check 2, retain h, gain b] ++ (if lost then [check k, retain 0] else [])

theorem route_iff (s h b k : Nat) (lost : Bool) :
    Feasible s (route h b k lost) ↔
      2 ≤ s ∧ (lost = true → k ≤ min s h + b) := by
  rw [← greedy_iff]
  cases lost <;> simp [route, greedy]

theorem no_stock_suffices (s : Nat) : ¬ Feasible s (route 0 0 1 true) := by
  simp [route_iff]

theorem weak_reading (s : Nat) : Feasible s (route 0 0 0 true) ↔ 2 ≤ s := by
  simp [route_iff]

/-- Pointwise minimum intervention with a fixed guaranteed delivery. -/
theorem least_exception (s h b k : Nat) :
    Feasible s (route h b k true) ↔
      max 2 (k - b) ≤ s ∧ k - b ≤ h := by
  simp [route_iff]
  omega

/-- The policy must handle every ordinary starting stock, all deliveries
    above a lower bound, all requests below an upper bound and both exits. -/
def Robust (h B K : Nat) : Prop :=
  ∀ s b k : Nat, ∀ lost : Bool, 2 ≤ s → B ≤ b → k ≤ K →
    greedy s (route h b k lost) = true

theorem robust_iff (h B K : Nat) : Robust h B K ↔ K ≤ min 2 h + B := by
  constructor
  · intro safe
    have ok := safe 2 B K true (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    exact ((route_iff ..).mp ((greedy_iff ..).mp ok)).2 rfl
  · intro bound s b k lost hs hb hk
    rw [greedy_iff, route_iff]
    exact ⟨hs, fun _ => by omega⟩

theorem one_is_least (h : Nat) : Robust h 0 1 ↔ 1 ≤ h := by
  rw [robust_iff]
  omega

/-- If W6 is a continuous invariant, W8 alone already breaks it. -/
theorem continuous_floor (s : Nat) :
    ¬ Feasible s [check 2, retain 0, check 2] := by
  rw [← greedy_iff]
  simp [greedy]

/-- W5 cancels the day's work. A single incident is enough to distinguish
    an entry floor from a post-incident floor, before any resupply. -/
theorem single_incident (s : Nat) :
    (Feasible s [check 2, spend 1] ↔ 2 ≤ s) ∧
    (Feasible s [check 2, spend 1, check 2] ↔ 3 ≤ s) := by
  simp [Feasible]
  omega

inductive Tint where
  | orange | blue | other
  deriving DecidableEq

/-- W9 read literally versus the explicit exception in tail rule 2. -/
def Literal (drop : Tint → Prop) : Prop :=
  (∀ c, c ≠ .orange → drop c) ∧ ¬drop .blue

theorem blue_conflict (drop : Tint → Prop) : ¬ Literal drop :=
  fun ⟨all, keep⟩ => keep (all .blue (by decide))

def ExceptionPlan (drop : Tint → Prop) : Prop :=
  (∀ c, c ≠ .orange → c ≠ .blue → drop c) ∧ ¬drop .blue ∧ ¬drop .orange

theorem unique_exception (drop : Tint → Prop) :
    ExceptionPlan drop ↔ ∀ c, drop c ↔ c = .other := by
  constructor
  · rintro ⟨remove, blue, orange⟩ c
    cases c <;> simp [orange, blue, remove .other (by decide) (by decide)]
  · intro pick
    refine ⟨fun c ho hb => (pick c).mpr ?_, ?_, ?_⟩
    · cases c <;> simp_all
    · simp [pick]
    · simp [pick]

end Glass
