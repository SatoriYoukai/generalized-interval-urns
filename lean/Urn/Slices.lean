import Urn.Deletion

noncomputable section
namespace Urn
open Finset
open scoped Classical

variable {K : Type} [DecidableEq K]

private theorem vec_nonneg (l u : K) : 0 ≤ unitVec l u := by
  unfold unitVec
  split <;> norm_num

/-- At the marked coordinate the gap between the two levels absorbs one ball.
At any other coordinate only the lower level can lose a ball. -/
private theorem shifted_bound_le (c : State K) (k l : K) {s t : ℤ} (hst : s < t) :
    Function.update c k s - unitVec l ≤ Function.update c k t - unitVec k := by
  intro u
  simp only [Pi.sub_apply]
  refine (sub_le_self _ (vec_nonneg l u)).trans ?_
  by_cases hu : u = k
  · subst u
    simp only [Function.update_self, unitVec]
    omega
  · simp [unitVec, hu]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

/-- Compare the two residual laws for the same deleted ball. It returns to
`k` on the high side and to an arbitrary `l` on the low side. -/
private theorem erased_cross {p : I → J → ℝ} (hp : Rows p) (L : I → J → K)
    (S : Finset I) (hD : Dom p L S) (C U : Finset K) (a b : State K)
    (f : Test K) (hCU : Disjoint C U) (hf : Inc U f) (k l : K) (hk : k ∉ U)
    {s t : ℤ} (hst : s < t) :
    val p L S C (Function.update a k t - unitVec k) (Function.update b k t - unitVec k)
        (fun x => f (x + unitVec k)) *
      mass p L S C (Function.update a k s - unitVec l) (Function.update b k s - unitVec l) ≤
    val p L S C (Function.update a k s - unitVec l) (Function.update b k s - unitVec l)
        (fun x => f (x + unitVec l)) *
      mass p L S C (Function.update a k t - unitVec k) (Function.update b k t - unitVec k) := by
  have hinc : Inc U (fun x => f (x + unitVec k)) := by
    intro x y h
    exact hf _ _ fun u hu => add_le_add (h u hu) le_rfl
  have h := hD C U _ _ _ _ _ hCU hinc (shifted_bound_le a k l hst) (shifted_bound_le b k l hst)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg hp L S C _ _))
  unfold val
  refine Finset.sum_le_sum fun ω _ => ?_
  split
  · refine mul_le_mul_of_nonneg_left (hf _ _ ?_) (wt_nonneg hp ω)
    intro u hu
    have hne : u ≠ k := by
      rintro rfl
      exact hk hu
    have hzero : unitVec k u = 0 := by simp [unitVec, hne]
    exact add_le_add le_rfl (hzero.le.trans (vec_nonneg l u))
  · exact le_rfl

private theorem weight_high {w x y a b : ℝ} (hw : 0 ≤ w) (h : x * a ≤ b * y) :
    w * x * a ≤ b * (w * y) := by
  rw [mul_assoc, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left h hw

private theorem weight_low {w x y a b : ℝ} (hw : 0 ≤ w) (h : x * a ≤ b * y) :
    x * (w * a) ≤ w * b * y := by
  rw [mul_left_comm x, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hw

/-- Mark a ball at coordinate `k` on the upper level, counting each outcome
`t` times. Split the lower level by the destination of that same ball. -/
theorem slices_of_smaller {p : I → J → ℝ} (hp : Rows p) (L : I → J → K) (T : Finset I)
    (ih : ∀ i ∈ T, Dom p L (T.erase i)) : Slices p L T := by
  intro C U a b f hCU hf k _ hk s t hst
  dsimp only
  by_cases ht : 0 < t
  · have hdis : Disjoint (insert k C) U := by
      refine Finset.disjoint_left.mpr ?_
      intro u hu hu'
      rcases Finset.mem_insert.mp hu with rfl | hmem
      · exact hk hu'
      · exact Finset.disjoint_left.mp hCU hmem hu'
    have high (g : Test K) := val_erase_level hp L T (insert k C)
      (Function.update a k t) (Function.update b k t) g k (mem_insert_self k C) (by simp)
    simp only [Function.update_self] at high
    have hpos : 0 < (t : ℝ) := by exact_mod_cast ht
    refine le_of_mul_le_mul_left ?_ hpos
    rw [← mul_assoc, mul_left_comm (t : ℝ), high f, high (fun _ => 1),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => weight_high ?_ ?_
    · refine Finset.sum_nonneg fun j _ => ?_
      split
      · exact hp.1 i j
      · exact le_rfl
    · have low (g : Test K) := val_erase hp L T (insert k C)
        (Function.update a k s) (Function.update b k s) g i hi
      rw [low (fun _ => 1), low f, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => weight_low (hp.1 i j) ?_
      exact erased_cross hp L (T.erase i) (ih i hi) (insert k C) U a b f
        hdis hf k (L i j) hk hst
  · have hs : s < 0 := by omega
    have empty_low (g : Test K) : val p L T (insert k C)
        (Function.update a k s) (Function.update b k s) g = 0 := by
      unfold val
      refine Finset.sum_eq_zero fun ω _ => if_neg ?_
      intro h
      have hupper := (h k (mem_insert_self k C)).2
      rw [Function.update_self] at hupper
      have hn : 0 ≤ load L T ω k := Finset.sum_nonneg fun i _ => vec_nonneg (L i (ω i)) k
      exact (not_le_of_gt hs) (hn.trans hupper)
    rw [empty_low (fun _ => 1), empty_low f, mul_zero, zero_mul]

end Urn
