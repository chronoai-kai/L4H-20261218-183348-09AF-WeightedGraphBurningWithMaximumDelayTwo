import ThreePathCalendar
import TwoPathCover

namespace YuWeightedBurning

/-- Three disjoint paths give the deadline when the original size conditions hold,
or when the first path is short and the remaining paths meet the packing bounds. -/
theorem ceiling_of_three_disjoint_paths_with_short_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delays : ∀ v, w v ≤ 2)
    {a b c d e f : V} (p : G.Walk a b) (q : G.Walk c d) (s : G.Walk e f)
    (hp : p.IsPath) (hq : q.IsPath) (hs : s.IsPath)
    (pq : ∀ v, v ∈ p.support → v ∉ q.support)
    (ps : ∀ v, v ∈ p.support → v ∉ s.support)
    (qs : ∀ v, v ∈ q.support → v ∉ s.support)
    (covers : ∀ v, v ∈ p.support ∨ v ∈ q.support ∨ v ∈ s.support) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
    ((7 ≤ k ∧ (k % 2 = 1 ∨ 2 ≤ p.length ∧ 2 ≤ q.length ∧ 2 ≤ s.length)) ∨
      (6 ≤ k ∧ p.length = 0 ∧ 2 ≤ q.length ∧ 2 ≤ s.length) ∨
      (9 ≤ k ∧ p.length = 1 ∧ 4 ≤ q.length ∧ 4 ≤ s.length)) →
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  classical
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
  change ((7 ≤ k ∧ (k % 2 = 1 ∨ 2 ≤ p.length ∧ 2 ≤ q.length ∧ 2 ≤ s.length)) ∨
    (6 ≤ k ∧ p.length = 0 ∧ 2 ≤ q.length ∧ 2 ≤ s.length) ∨
    (9 ≤ k ∧ p.length = 1 ∧ 4 ≤ q.length ∧ 4 ≤ s.length)) → _
  intro condition
  have sqrtLe : Real.sqrt ((Fintype.card V : ℝ) * 2) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * 2 by positivity)
  have nLe : Fintype.card V * 2 ≤ k ^ 2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) * 2 ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * 2)])
  have disjointPQ : Disjoint p.support.toFinset q.support.toFinset := by
    simpa [Finset.disjoint_left] using pq
  have disjointPS : Disjoint p.support.toFinset s.support.toFinset := by
    simpa [Finset.disjoint_left] using ps
  have disjointQS : Disjoint q.support.toFinset s.support.toFinset := by
    simpa [Finset.disjoint_left] using qs
  have unionDisjoint : Disjoint (p.support.toFinset ∪ q.support.toFinset) s.support.toFinset :=
    Finset.disjoint_union_left.mpr ⟨disjointPS, disjointQS⟩
  have lengths : p.length + 1 + (q.length + 1) + (s.length + 1) ≤ Fintype.card V := by
    have h := Finset.card_le_univ (p.support.toFinset ∪ q.support.toFinset ∪ s.support.toFinset)
    rw [Finset.card_union_of_disjoint unionDisjoint, Finset.card_union_of_disjoint disjointPQ,
      List.toFinset_card_of_nodup hp.support_nodup, List.toFinset_card_of_nodup hq.support_nodup,
      List.toFinset_card_of_nodup hs.support_nodup, SimpleGraph.Walk.length_support,
      SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at h
    exact h
  have coverIndices (v : V) : ∃ i j, j < (![p.length + 1, q.length + 1, s.length + 1] :
      Fin 3 → ℕ) i ∧ (![p.getVert, q.getVert, s.getVert] : Fin 3 → ℕ → V) i j = v := by
    rcases covers v with left | middle | right
    · obtain ⟨j, hj, hv⟩ := index_of_mem_support p left
      exact ⟨0, j, hj, hv⟩
    · obtain ⟨j, hj, hv⟩ := index_of_mem_support q middle
      exact ⟨1, j, hj, hv⟩
    · obtain ⟨j, hj, hv⟩ := index_of_mem_support s right
      exact ⟨2, j, hj, hv⟩
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  refine legal_calendar_of_three_covering_walks (k := k) ![p.getVert, q.getVert, s.getVert]
    ?_ delays coverIndices ?_
  · intro side i
    fin_cases side
    · exact walk_steps p i
    · exact walk_steps q i
    · exact walk_steps s i
  · have cap := sq_le_weighted_walkCapacity (by decide : 0 < 2) k
    have bound : p.length + 1 + (q.length + 1) + (s.length + 1) ≤ walkCapacity 2 k := by
      omega
    rcases condition with ⟨deadline, odd | ⟨longP, longQ, longS⟩⟩ |
        ⟨deadline, first, second, third⟩ | ⟨deadline, first, second, third⟩
    · have excess := walkCapacity_identity (by decide : 0 < 2) k
      rw [odd] at excess
      norm_num at excess
      exact three_paths_fit_with_slack (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact three_paths_fit_at_capacity deadline (by omega) (by omega) (by omega) bound
    · have h : p.length + 1 = 1 := by omega
      rw [h]
      exact three_paths_fit_with_singleton deadline (by omega) (by omega) (by omega)
    · have h : p.length + 1 = 2 := by omega
      rw [h]
      exact three_paths_fit_with_two_vertices deadline (by omega) (by omega) (by omega)

/-- Three vertex-disjoint paths give the deadline under the original size conditions. -/
theorem ceiling_of_three_disjoint_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delays : ∀ v, w v ≤ 2)
    {a b c d e f : V} (p : G.Walk a b) (q : G.Walk c d) (s : G.Walk e f)
    (hp : p.IsPath) (hq : q.IsPath) (hs : s.IsPath)
    (pq : ∀ v, v ∈ p.support → v ∉ q.support)
    (ps : ∀ v, v ∈ p.support → v ∉ s.support)
    (qs : ∀ v, v ∈ q.support → v ∉ s.support)
    (covers : ∀ v, v ∈ p.support ∨ v ∈ q.support ∨ v ∈ s.support) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
    7 ≤ k → (k % 2 = 1 ∨ 2 ≤ p.length ∧ 2 ≤ q.length ∧ 2 ≤ s.length) →
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  dsimp only
  intro enough condition
  exact ceiling_of_three_disjoint_paths_with_short_paths delays p q s hp hq hs pq ps qs covers
    (Or.inl ⟨enough, condition⟩)

end YuWeightedBurning

#print axioms YuWeightedBurning.ceiling_of_three_disjoint_paths

#print axioms YuWeightedBurning.ceiling_of_three_disjoint_paths_with_short_paths
