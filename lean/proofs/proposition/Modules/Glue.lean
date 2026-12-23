import Summable

open Filter Topology

namespace CantorBorel

def splice (a b : Seq) (m : ℕ) : Seq := fun n => if n < m then a n else b n

def legal (q x : Seq) : Prop := ∀ n, x n < q n

theorem legal_splice {q a b : Seq} (m : ℕ) (ha : legal q a) (hb : legal q b) :
    legal q (splice a b m) := by
  intro n
  unfold splice
  split_ifs
  · exact ha n
  · exact hb n

/-- A finite observation has a bounded response to replacement of a far tail. -/
structure Stat where
  value : Seq → ℕ → ℝ
  weight : ℕ → ℝ
  center : ℝ
  errorBound : ℝ
  envelope : ℝ
  bound_nonnegative : 0 ≤ errorBound
  envelope_nonnegative : 0 ≤ envelope
  weight_monotone : Monotone weight
  weight_nonnegative : ∀ n, 0 ≤ weight n

def Stat.error (s : Stat) (x : Seq) (n : ℕ) : ℝ := s.value x n - s.center * s.weight n
def Stat.converges (s : Stat) (x : Seq) : Prop :=
  Tendsto (fun n => s.error x n / s.weight n) atTop (𝓝 0)

def Stat.local (s : Stat) (q : Seq) : Prop :=
  (∀ a, legal q a → ∀ n, |s.value a n| ≤ s.envelope * n) ∧
  (∀ a b, legal q a → legal q b → ∀ m n, n ≤ m →
    |s.value (splice a b m) n - s.value a n| ≤ s.errorBound) ∧
  (∀ a b, legal q a → legal q b → ∀ m n, m ≤ n →
    |s.value (splice a b m) n - s.value b n - s.value a m + s.value b m| ≤ s.errorBound)

theorem change_prefix (s : Stat) (q : Seq) (h : s.local q)
    (a b : Seq) (ha : legal q a) (hb : legal q b) (m n : ℕ) (hmn : m ≤ n) :
    |s.error (splice a b m) n - s.error b n| ≤
      2 * s.envelope * m + s.errorBound := by
  have z := h.2.2 a b ha hb m n hmn
  unfold Stat.error
  have e : s.value (splice a b m) n - s.center * s.weight n -
      (s.value b n - s.center * s.weight n) =
      (s.value (splice a b m) n - s.value b n - s.value a m + s.value b m) +
      (s.value a m - s.value b m) := by ring
  rw [e]
  calc
    _ ≤ |s.value (splice a b m) n - s.value b n - s.value a m + s.value b m| +
        |s.value a m - s.value b m| := abs_add_le _ _
    _ ≤ s.errorBound + (|s.value a m| + |s.value b m|) := by
      apply add_le_add z
      exact abs_sub _ _
    _ ≤ 2 * s.envelope * m + s.errorBound := by linarith [h.1 a ha m,h.1 b hb m]

theorem change_suffix (s : Stat) (q : Seq) (h : s.local q)
    (a b : Seq) (ha : legal q a) (hb : legal q b) (m n : ℕ) (hmn : n ≤ m) :
    |s.error (splice a b m) n - s.error a n| ≤ s.errorBound := by
  unfold Stat.error
  rw [show s.value (splice a b m) n - s.center * s.weight n -
      (s.value a n - s.center * s.weight n) =
    s.value (splice a b m) n - s.value a n by ring]
  exact h.2.1 a b ha hb m n hmn

theorem error_mid (s : Stat) (q : Seq) (h : s.local q)
    (a b : Seq) (ha : legal q a) (hb : legal q b) (m n : ℕ) (hmn : m ≤ n) :
    |s.error (splice a b m) n| ≤
      |s.error b n| + |s.error a m| + |s.error b m| + s.errorBound := by
  have z := h.2.2 a b ha hb m n hmn
  have e : s.error (splice a b m) n =
      (s.value (splice a b m) n - s.value b n - s.value a m + s.value b m) +
      s.error b n + s.error a m - s.error b m := by unfold Stat.error; ring
  rw [e]
  have t1 : |(s.value (splice a b m) n - s.value b n - s.value a m + s.value b m) +
       s.error b n| ≤ s.errorBound + |s.error b n| := (abs_add_le _ _).trans (add_le_add z le_rfl)
  have t2 := (abs_add_le ((s.value (splice a b m) n - s.value b n - s.value a m + s.value b m) +
       s.error b n) (s.error a m)).trans (add_le_add t1 le_rfl)
  exact (abs_sub _ _).trans (by linarith)

theorem diverge_eventually (s : Stat) (hd : Tendsto s.weight atTop atTop) (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, C ≤ s.weight n :=
  eventually_atTop.mp (tendsto_atTop.mp hd C)

def agreesBefore (a b : Seq) (m : ℕ) : Prop := ∀ n < m, a n = b n

theorem splice_eq_of_agree (a b : Seq) (m : ℕ) (ha : agreesBefore a b m) :
    splice a b m = b := by
  funext n
  by_cases hn : n < m
  · simp [splice, hn, ha n hn]
  · simp [splice, hn]

theorem error_of_agree (s : Stat) (q : Seq) (h : s.local q)
    (a b : Seq) (ha : legal q a) (hb : legal q b) (m n : ℕ)
    (agree : agreesBefore a b m) (hmn : n ≤ m) :
    |s.error b n - s.error a n| ≤ s.errorBound := by
  simpa [splice_eq_of_agree a b m agree] using change_suffix s q h a b ha hb m n hmn

/-- Error at the final end of a new piece, divided by its own divergent weight. -/
theorem endpoint_good (s : Stat) (q : Seq) (h : s.local q)
    (a b : Seq) (ha : legal q a) (hb : legal q b) (m n : ℕ) (hmn : m ≤ n)
    (δ : ℝ) (good : |s.error b n| ≤ δ * s.weight n)
    (large : 2 * s.envelope * m + s.errorBound ≤ δ * s.weight n) :
    |s.error (splice a b m) n| ≤ 2 * δ * s.weight n := by
  have bound := change_prefix s q h a b ha hb m n hmn
  have t := abs_add_le (s.error (splice a b m) n - s.error b n) (s.error b n)
  rw [sub_add_cancel] at t
  linarith

/-- A deviation at the end of a piece survives changing any bounded prefix. -/
theorem endpoint_bad (s : Stat) (q : Seq) (h : s.local q)
    (a b : Seq) (ha : legal q a) (hb : legal q b) (m n : ℕ) (hmn : m ≤ n)
    (ε : ℝ) (bad : ε * s.weight n ≤ |s.error b n|)
    (large : 2 * s.envelope * m + s.errorBound ≤ ε / 4 * s.weight n) :
    3 * ε / 4 * s.weight n ≤ |s.error (splice a b m) n| := by
  have bound := change_prefix s q h a b ha hb m n hmn
  have t := abs_sub (s.error (splice a b m) n - s.error b n) (s.error (splice a b m) n)
  rw [sub_sub_cancel_left, abs_neg] at t
  linarith

end CantorBorel
