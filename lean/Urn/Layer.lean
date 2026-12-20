import Urn.Basic

/-! Exact-coordinate decompositions of the unnormalized expectations. -/

noncomputable section
namespace Urn
open Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K]

theorem val_zero_of_mass_zero {p : I → J → ℝ} {L : I → J → K} {T : Finset I}
    {C : Finset K} {a b : State K} (hp : Rows p) (h : mass p L T C a b = 0)
    (f : Test K) : val p L T C a b f = 0 := by
  have hn : ∀ ω ∈ (univ : Finset (I → J)), 0 ≤
      (if hit C a b (load L T ω) then wt p ω * 1 else 0) := by
    intro ω _
    split
    · simpa only [mul_one] using wt_nonneg hp ω
    · exact le_rfl
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h
  unfold val
  refine Finset.sum_eq_zero fun ω hω => ?_
  by_cases hx : hit C a b (load L T ω)
  · have hw : wt p ω = 0 := by simpa only [if_pos hx, mul_one] using hz ω hω
    rw [if_pos hx, hw, zero_mul]
  · rw [if_neg hx]

theorem layer_hit {C : Finset K} {k : K} (hk : k ∉ C) (a b x : State K) (s t : ℤ) :
    hit (insert k C) (Function.update a k s) (Function.update b k t) x ↔
      hit C a b x ∧ s ≤ x k ∧ x k ≤ t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      have hne : j ≠ k := by rintro rfl; exact hk hj
      simpa only [Function.update_of_ne hne] using h j (mem_insert.mpr (Or.inr hj))
    · simpa only [Function.update_self] using h k (mem_insert_self k C)
  · rintro ⟨h, hs, ht⟩ j hji
    rcases mem_insert.mp hji with rfl | hj
    · simpa only [Function.update_self] using And.intro hs ht
    · have hne : j ≠ k := by rintro rfl; exact hk hj
      simpa only [Function.update_of_ne hne] using h j hj

theorem layer_hit_eq {C : Finset K} {k : K} (hk : k ∉ C) (a b x : State K) (r : ℤ) :
    hit (insert k C) (Function.update a k r) (Function.update b k r) x ↔
      x k = r ∧ hit C a b x := by
  rw [layer_hit hk]
  exact ⟨fun h => ⟨le_antisymm h.2.2 h.2.1, h.1⟩,
    fun h => ⟨h.2, h.1.ge, h.1.le⟩⟩

variable (p : I → J → ℝ) (L : I → J → K) (T : Finset I)
  (C : Finset K) (a b : State K) (f : Test K) (k : K)

/-- Only the layer at the realized value of the coordinate can contribute. -/
theorem val_insert_mul_layers (hk : k ∉ C) (s t : ℤ) (g : ℤ → ℝ) :
    val p L T (insert k C) (Function.update a k s) (Function.update b k t)
      (fun x => f x * g (x k)) =
    ∑ r ∈ Icc s t,
      val p L T (insert k C) (Function.update a k r) (Function.update b k r) f * g r := by
  unfold val
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [layer_hit_eq hk]
  simp only [layer_hit hk]
  by_cases h : hit C a b (load L T ω)
  · simp only [h, and_true, true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_Icc, mul_assoc]
  · simp [h]

theorem val_insert_layers (hk : k ∉ C) (s t : ℤ) :
    val p L T (insert k C) (Function.update a k s) (Function.update b k t) f =
    ∑ r ∈ Icc s t,
      val p L T (insert k C) (Function.update a k r) (Function.update b k r) f := by
  simpa only [mul_one] using val_insert_mul_layers p L T C a b f k hk s t (fun _ => 1)

theorem val_mul_layers_mem (hk : k ∈ C) (g : ℤ → ℝ) :
    val p L T C a b (fun x => f x * g (x k)) =
    ∑ r ∈ Icc (a k) (b k),
      val p L T C (Function.update a k r) (Function.update b k r) f * g r := by
  have hu (z : State K) : Function.update z k (z k) = z := by
    funext j
    by_cases hj : j = k <;> simp [hj]
  simpa only [insert_erase hk, hu] using
    val_insert_mul_layers p L T (C.erase k) a b f k (by simp) (a k) (b k) g

theorem val_layers_mem (hk : k ∈ C) :
    val p L T C a b f =
    ∑ r ∈ Icc (a k) (b k),
      val p L T C (Function.update a k r) (Function.update b k r) f := by
  simpa only [mul_one] using val_mul_layers_mem p L T C a b f k hk (fun _ => 1)

omit [Fintype I] [Fintype J] [DecidableEq I] in
private theorem layer_bounds (ω : I → J) :
    0 ≤ load L T ω k ∧ load L T ω k ≤ (T.card : ℤ) := by
  unfold load
  constructor
  · exact Finset.sum_nonneg fun i _ => by unfold unitVec; split <;> norm_num
  · calc
      _ ≤ ∑ _i ∈ T, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
        unfold unitVec
        split <;> norm_num
      _ = _ := by simp

theorem val_mul_layers (hk : k ∉ C) (g : ℤ → ℝ) :
    val p L T C a b (fun x => f x * g (x k)) =
    ∑ r ∈ Icc (0 : ℤ) (T.card : ℤ),
      val p L T (insert k C) (Function.update a k r) (Function.update b k r) f * g r := by
  rw [← val_insert_mul_layers p L T C a b f k hk 0 (T.card : ℤ) g]
  unfold val
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [layer_hit hk, layer_bounds L T k ω, and_true]

theorem val_layers (hk : k ∉ C) :
    val p L T C a b f =
    ∑ r ∈ Icc (0 : ℤ) (T.card : ℤ),
      val p L T (insert k C) (Function.update a k r) (Function.update b k r) f := by
  simpa only [mul_one] using val_mul_layers p L T C a b f k hk (fun _ => 1)

end Urn
