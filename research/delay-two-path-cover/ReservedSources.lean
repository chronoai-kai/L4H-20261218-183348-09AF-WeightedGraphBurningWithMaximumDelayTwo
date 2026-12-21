import WalkCalendar

namespace YuWeightedBurning

private theorem exists_covering_interval (W k i : ℕ) (hi : i < walkCapacity W k) :
    ∃ j < k, walkCapacity W j ≤ i ∧ i < walkCapacity W (j + 1) := by
  induction k with
  | zero => simp [walkCapacity] at hi
  | succ k ih =>
    by_cases before : i < walkCapacity W k
    · obtain ⟨j, hj, lower, upper⟩ := ih before
      exact ⟨j, by omega, lower, upper⟩
    · exact ⟨k, Nat.lt_succ_self _, by omega, hi⟩

private theorem activeBy_of_source_extension {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {P S : Calendar V} (extendsSources : ∀ t v, P t = some v → S t = some v)
    {r : ℕ} {v : V} (h : ActiveBy G w P r v) : ActiveBy G w S r v := by
  induction h with
  | source hs ht => exact .source (extendsSources _ _ hs) ht
  | transmit _ e ht ih => exact .transmit ih e ht

/-- A prefix calendar covers some vertices while the remaining rounds cover a walk. -/
theorem legal_calendar_of_reserved_sources {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {W m p k : ℕ} (P : Calendar V)
    (prefixOnly : ∀ t ≥ p, P t = none)
    (f : ℕ → V) (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) (covers : ∀ v, ActiveBy G w P k v ∨ ∃ i < m, f i = v)
    (capacity : m ≤ walkCapacity W (k - p)) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  let S : Calendar V := fun t =>
    if t < p then P t else
      some (f (walkCapacity W (k - 1 - t) + (k - 1 - t) / W))
  have hExtend (t : ℕ) (v : V) (hv : P t = some v) : S t = some v := by
    by_cases ht : t < p
    · simpa [S, ht] using hv
    · simp [prefixOnly t (by omega)] at hv
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  rcases covers v with hP | ⟨i, hi, rfl⟩
  · exact activeBy_of_source_extension hExtend hP
  · obtain ⟨j, hj, lower, upper⟩ := exists_covering_interval W (k - p) i
      (hi.trans_le capacity)
    let center := walkCapacity W j + j / W
    rw [walkCapacity_succ] at upper
    refine reach_of_center (center := center) steps delay (by omega : j < k) ?_ ?_ ?_
    · have htime : ¬ k - 1 - j < p := by omega
      have hflip : k - 1 - (k - 1 - j) = j := by omega
      simp [S, htime, hflip, center]
    · dsimp [center]
      omega
    · dsimp [center]
      omega

theorem delayTwo_of_reserved_sources {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → ℕ} (hmax : maximumDelay w = 2)
    {m p : ℕ} (P : Calendar V) (prefixOnly : ∀ t ≥ p, P t = none)
    (f : ℕ → V) (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (covers : ∀ v, ActiveBy G w P (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * 2))) v ∨
      ∃ i < m, f i = v)
    (capacity : m ≤ walkCapacity 2 (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * 2)) - p)) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (maximumDelay w : ℝ)))) := by
  have hdelay (v : V) : w v ≤ 2 := by
    rw [← hmax]
    exact Finset.le_sup (f := w) (Finset.mem_univ v)
  simpa [hmax] using legal_calendar_of_reserved_sources P prefixOnly f steps hdelay covers capacity

end YuWeightedBurning
