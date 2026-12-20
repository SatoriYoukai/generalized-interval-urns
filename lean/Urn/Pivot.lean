import Urn.Cov

noncomputable section
namespace Urn
open Finset
open scoped Classical

variable {I J K : Type} [Fintype K] [DecidableEq K]

private theorem pivot_load_total (L : I → J → K) (T : Finset I) (ω : I → J) :
    (∑ k : K, (load L T ω k : ℝ)) = (T.card : ℝ) := by
  have h : (∑ k : K, load L T ω k) = (T.card : ℤ) := by
    unfold load
    rw [Finset.sum_comm]
    simp [unitVec]
  rw [← Int.cast_sum, h]
  simp

variable [Fintype I] [Fintype J] [DecidableEq I]

private theorem pivot_val_total (p : I → J → ℝ) (L : I → J → K) (T : Finset I)
    (C : Finset K) (a b : State K) (f : Test K) :
    (∑ k : K, val p L T C a b (fun x => f x * (x k : ℝ))) =
      val p L T C a b f * (T.card : ℝ) := by
  unfold val
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro ω _
  by_cases h : hit C a b (load L T ω)
  · simp only [if_pos h]
    rw [← Finset.mul_sum, ← Finset.mul_sum, pivot_load_total, mul_assoc]
  · simp [h]

/-- The covariances with all coordinates sum to zero, and those outside
the support of the increasing test are nonpositive. -/
theorem exists_pivot {p : I → J → ℝ} {L : I → J → K} {T : Finset I}
    {C U : Finset K} {a b : State K} {f : Test K}
    (hp : Rows p) (hs : Slices p L T) (hd : Disjoint C U) (hf : Inc U f)
    (hu : U.Nonempty) :
    ∃ k ∈ U, val p L T C a b f * val p L T C a b (fun x => (x k : ℝ)) ≤
      val p L T C a b (fun x => f x * (x k : ℝ)) * mass p L T C a b := by
  let A := fun k : K => val p L T C a b (fun x => f x * (x k : ℝ)) * mass p L T C a b
  let B := fun k : K => val p L T C a b f * val p L T C a b (fun x => (x k : ℝ))
  have heq : (∑ k, A k) = ∑ k, B k := by
    have hm : (∑ k : K, val p L T C a b (fun x => (x k : ℝ))) =
        mass p L T C a b * (T.card : ℝ) := by
      simpa only [one_mul] using pivot_val_total p L T C a b (fun _ => 1)
    dsimp only [A, B]
    rw [← Finset.sum_mul, ← Finset.mul_sum, pivot_val_total, hm]
    ring
  by_contra hnone
  have hlt : ∀ k ∈ U, A k < B k := by
    intro k hk
    exact lt_of_not_ge (fun h => hnone ⟨k, hk, h⟩)
  obtain ⟨k, hk⟩ := hu
  have hsum : (∑ u, A u) < ∑ u, B u := by
    refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ k, hlt k hk⟩
    intro u _
    by_cases h : u ∈ U
    · exact (hlt u h).le
    · exact nc_coord hp L T hs C U a b f hd hf u h
  exact (ne_of_lt hsum) heq

end Urn
