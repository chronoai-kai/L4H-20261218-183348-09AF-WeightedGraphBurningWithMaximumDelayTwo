import WalkCalendar
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace YuWeightedBurning

open Finset

private theorem path_activation_origin {n : ℕ} {S : Calendar (Fin n)} {k : ℕ}
    {v : Fin n} (h : ActiveBy (SimpleGraph.pathGraph n) (fun _ => 2) S k v) :
    ∃ t a, S t = some a ∧ t + 1 ≤ k ∧
      v.val ≤ a.val + (k - 1 - t) / 2 ∧ a.val ≤ v.val + (k - 1 - t) / 2 := by
  induction h with
  | source selected time =>
    exact ⟨_, _, selected, time, by omega, by omega⟩
  | transmit _ adj time ih =>
    rcases ih with ⟨t, a, selected, ignited, lower, upper⟩
    rw [SimpleGraph.pathGraph_adj] at adj
    exact ⟨t, a, selected, by omega, by omega, by omega⟩

private def pathBall {n : ℕ} (S : Calendar (Fin n)) (k t : ℕ) : Finset ℕ :=
  match S t with
  | none => ∅
  | some v => Icc (v.val - (k - 1 - t) / 2) (v.val + (k - 1 - t) / 2)

private theorem card_pathBall {n : ℕ} (S : Calendar (Fin n)) (k t : ℕ) :
    (pathBall S k t).card ≤ 2 * ((k - 1 - t) / 2) + 1 := by
  unfold pathBall
  split
  · simp
  · rw [Nat.card_Icc]
    omega

theorem path_capacity_necessary {n k : ℕ} {S : Calendar (Fin n)}
    (h : Completes (SimpleGraph.pathGraph n) (fun _ => 2) S k) :
    n ≤ walkCapacity 2 k := by
  have subset : range n ⊆ (range k).biUnion (pathBall S k) := by
    intro x hx
    let v : Fin n := ⟨x, mem_range.mp hx⟩
    obtain ⟨t, a, selected, time, lower, upper⟩ := path_activation_origin (h v)
    apply mem_biUnion.mpr ⟨t, mem_range.mpr (by omega), ?_⟩
    rw [pathBall, selected, mem_Icc]
    change a.val - (k - 1 - t) / 2 ≤ v.val ∧ v.val ≤ a.val + (k - 1 - t) / 2
    exact ⟨by omega, lower⟩
  calc
    n = (range n).card := (card_range n).symm
    _ ≤ ((range k).biUnion (pathBall S k)).card := card_le_card subset
    _ ≤ ∑ t ∈ range k, (pathBall S k t).card := card_biUnion_le
    _ ≤ ∑ t ∈ range k, (2 * ((k - 1 - t) / 2) + 1) :=
      sum_le_sum (fun t _ => card_pathBall S k t)
    _ = walkCapacity 2 k := sum_range_reflect (fun j : ℕ => 2 * (j / 2) + 1) k

private theorem path_capacity_sufficient {n k : ℕ} (hn : 0 < n) (h : n ≤ walkCapacity 2 k) :
    ∃ S : Calendar (Fin n), Legal (SimpleGraph.pathGraph n) (fun _ => 2) S ∧
      Completes (SimpleGraph.pathGraph n) (fun _ => 2) S k := by
  let f (i : ℕ) : Fin n := ⟨min i (n - 1), by omega⟩
  have steps (i : ℕ) : f i = f (i + 1) ∨ (SimpleGraph.pathGraph n).Adj (f i) (f (i + 1)) := by
    by_cases hi : i < n - 1
    · right
      rw [SimpleGraph.pathGraph_adj]
      left
      change min i (n - 1) + 1 = min (i + 1) (n - 1)
      rw [min_eq_left (by omega), min_eq_left (by omega)]
    · left
      apply Fin.ext
      change min i (n - 1) = min (i + 1) (n - 1)
      rw [min_eq_right (by omega), min_eq_right (by omega)]
  apply legal_calendar_of_two_covering_walks f f steps steps (fun _ => le_rfl)
    (left := n) (right := 0) (by decide) _ (by simpa using h)
  intro v
  refine Or.inl ⟨v.val, v.isLt, Fin.ext ?_⟩
  change min v.val (n - 1) = v.val
  exact min_eq_left (by omega)

theorem path_uniform_two_deadline {n k : ℕ} (hn : 0 < n) :
    (∃ S : Calendar (Fin n), Legal (SimpleGraph.pathGraph n) (fun _ => 2) S ∧
      Completes (SimpleGraph.pathGraph n) (fun _ => 2) S k) ↔ 2 * n ≤ k^2 + 1 := by
  have exactCapacity : 2 * walkCapacity 2 k = k^2 + k % 2 := by
    have identity := walkCapacity_identity (by decide : 0 < (2 : ℕ)) k
    have parity : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases parity with h | h <;> rw [h] at identity ⊢ <;> omega
  have parity : k^2 % 2 = k % 2 := by
    rw [pow_two, Nat.mul_mod]
    have cases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases cases with h | h <;> simp [h]
  constructor
  · rintro ⟨S, _, complete⟩
    have le := path_capacity_necessary complete
    omega
  · intro enough
    exact path_capacity_sufficient hn (by omega)

end YuWeightedBurning

#print axioms YuWeightedBurning.path_uniform_two_deadline
