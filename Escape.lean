import Model

/-! W9: a finite search before the five-minute deadline. The list records the
    policy's actions following only negative observations. A positive test
    crosses a real exit immediately. No false positives are allowed. -/
namespace Glass.Search

inductive Result where
  | outside
  | waiting
  deriving DecidableEq, Repr

open Result

/-- The environment may hide the fixed exit on at most e correct visits.
    It can also reveal it earlier. A wrong sector costs no error budget. -/
inductive Run (door : Nat) : Nat → List Nat → Result → Prop where
  | done : Run door e [] waiting
  | cross : Run door e (door :: xs) outside
  | miss : Run door e xs r → Run door (e+1) (door :: xs) r
  | wrong : j ≠ door → Run door e xs r → Run door e (j :: xs) r

theorem live (door e : Nat) (xs : List Nat) : ∃ r, Run door e xs r := by
  induction xs with
  | nil => exact ⟨_, .done⟩
  | cons j xs ih =>
    by_cases hj : j = door
    · subst j; exact ⟨_, .cross⟩
    · exact ⟨_, .wrong hj ih.choose_spec⟩

theorem failure_iff (door e : Nat) (xs : List Nat) :
    Run door e xs waiting ↔ xs.count door ≤ e := by
  induction xs generalizing e with
  | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => .done⟩
  | cons j xs ih =>
    constructor
    · intro run
      cases run with
      | miss rest => rw [List.count_cons_self]; exact Nat.succ_le_succ ((ih _).mp rest)
      | wrong ne rest => simpa [List.count_cons, ne] using (ih _).mp rest
    · intro count
      by_cases hj : j = door
      · subst j
        rw [List.count_cons_self] at count
        cases e with
        | zero => omega
        | succ e => exact .miss ((ih e).mpr (by omega))
      · exact .wrong hj ((ih e).mpr (by simpa [List.count_cons, hj] using count))

def Wins (n e : Nat) (xs : List Nat) : Prop :=
  ∀ door, door < n → ∀ r, Run door e xs r → r = outside

theorem wins_iff (n e : Nat) (xs : List Nat) :
    Wins n e xs ↔ ∀ i, i < n → e + 1 ≤ xs.count i := by
  constructor
  · intro safe i hi
    apply Classical.byContradiction
    intro low
    cases safe i hi waiting ((failure_iff ..).mpr (by omega))
  · intro hits i hi r run
    cases r with
    | outside => rfl
    | waiting =>
      have := (failure_iff ..).mp run
      have := hits i hi
      omega

/-- Sum of visits to the n candidate sectors. Invalid probes only waste time. -/
def visits (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => visits xs n + xs.count n

theorem visits_cons (xs : List Nat) (j n : Nat) :
    visits (j :: xs) n = visits xs n + if j < n then 1 else 0 := by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits, visits, ih, List.count_cons]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega

theorem visit_budget (xs : List Nat) (n : Nat) : visits xs n ≤ xs.length := by
  induction xs with
  | nil => induction n <;> simp_all [visits]
  | cons j xs ih =>
    rw [visits_cons, List.length_cons]
    split <;> omega

theorem lower_bound {n e : Nat} {xs : List Nat} (win : Wins n e xs) :
    n * (e+1) ≤ xs.length := by
  apply Nat.le_trans _ (visit_budget xs n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, visits]
    have hits := (wins_iff ..).mp win
    exact Nat.add_le_add
      (ih ((wins_iff ..).mpr fun i hi => hits i (by omega)))
      (hits n (by omega))

/-- Sweep every candidate in the same order, stopping on recognition. -/
def sweep (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => List.range n ++ sweep n k

theorem length_sweep (n k : Nat) : (sweep n k).length = n * k := by
  induction k <;> simp_all [sweep, Nat.mul_succ, Nat.add_comm]

theorem sweep_wins (n e : Nat) : Wins n e (sweep n (e+1)) := by
  apply (wins_iff ..).mpr
  intro i hi
  suffices ∀ k, (sweep n k).count i = k by simp only [this, Nat.le_refl]
  intro k
  induction k <;> simp_all [sweep, List.count_range, Nat.add_comm]

theorem escape_iff (n e t : Nat) :
    (∃ xs, xs.length ≤ t ∧ Wins n e xs) ↔ n * (e+1) ≤ t := by
  constructor
  · rintro ⟨_, len, win⟩
    exact Nat.le_trans (lower_bound win) len
  · intro bound
    exact ⟨sweep n (e+1), by rwa [length_sweep], sweep_wins n e⟩

/-- Stress test: the optimal threshold is six. -/
theorem five_probes_fail (xs : List Nat) (len : xs.length ≤ 5) :
    ∃ i, i < 3 ∧ Run i 1 xs waiting := by
  apply Classical.byContradiction
  intro bad
  have win : Wins 3 1 xs := by
    intro i hi r run
    cases r with
    | outside => rfl
    | waiting => exact (bad ⟨i,hi,run⟩).elim
  have := lower_bound win
  omega

/-- Compliance accepts a fully supplied fallback. Winning requires crossing. -/
def Complies (n e s h b k : Nat) (xs : List Nat) : Prop :=
  2 ≤ s ∧ ∀ i, i < n → ∀ r, Run i e xs r →
    Feasible s (route h b k (decide (r = waiting)))

theorem complies_iff (n e s h b k : Nat) (xs : List Nat) :
    Complies n e s h b k xs ↔
      2 ≤ s ∧ (Wins n e xs ∨ k ≤ min s h + b) := by
  constructor
  · rintro ⟨hs, all⟩
    refine ⟨hs, ?_⟩
    by_cases enough : k ≤ min s h + b
    · exact Or.inr enough
    · left
      intro i hi r run
      cases r with
      | outside => rfl
      | waiting => exact (enough (((route_iff ..).mp (all i hi _ run)).2 rfl)).elim
  · rintro ⟨hs, ok⟩
    refine ⟨hs, fun i hi r run => (route_iff ..).mpr ⟨hs, fun wait => ?_⟩⟩
    rcases ok with win | enough
    · simp [win i hi r run] at wait
    · exact enough

theorem unmodified_route (n e t s : Nat) (stock : 2 ≤ s) :
    (∃ xs, xs.length ≤ t ∧ Complies n e s 0 0 1 xs) ↔ n * (e+1) ≤ t := by
  simpa [complies_iff, stock] using escape_iff n e t

end Glass.Search
