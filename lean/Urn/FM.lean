import Urn.Step
import Urn.Pivot

noncomputable section
namespace Urn
open Finset
open scoped Classical

variable {I J K : Type} [DecidableEq K]

private theorem fm_fix_inc {U : Finset K} {f : Test K} (hf : Inc U f) (k : K) (r : ℤ) :
    Inc (U.erase k) (fun x => f (Function.update x k r)) := by
  intro x y h
  apply hf
  intro j hj
  by_cases e : j = k
  · subst j
    simp
  · simpa only [Function.update_of_ne e] using h j (Finset.mem_erase.mpr ⟨e, hj⟩)

variable [Fintype I] [Fintype J] [DecidableEq I]

private theorem fm_val_scale (p : I → J → ℝ) (L : I → J → K) (T : Finset I)
    (C : Finset K) (a b : State K) (c : ℝ) (g : Test K) :
    val p L T C a b (fun x => c * g x) = c * val p L T C a b g := by
  unfold val
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ω _
  by_cases h : hit C a b (load L T ω)
  · simp only [if_pos h]
    exact mul_left_comm _ _ _
  · simp only [if_neg h, mul_zero]

private theorem fm_empty (p : I → J → ℝ) (L : I → J → K) (T : Finset I)
    (C : Finset K) (a b : State K) (f g : Test K) (hf : Inc ∅ f) :
    NC p L T C a b f g := by
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, f = fun _ => c := by
    refine ⟨f 0, ?_⟩
    funext x
    exact le_antisymm (hf x 0 (by simp)) (hf 0 x (by simp))
  have hc : val p L T C a b (fun _ => c) = c * mass p L T C a b := by
    simpa only [mul_one] using fm_val_scale p L T C a b c (fun _ => 1)
  unfold NC
  rw [fm_val_scale p L T C a b c g, hc]
  exact le_of_eq (mul_right_comm _ _ _)

variable [Fintype K]

/-- Negative association when the coordinates supporting the first test are binary.
At each step the chosen coordinate moves from the first support into the conditioning set. -/
theorem na {p : I → J → ℝ} (hp : Rows p) (L : I → J → K) (T : Finset I)
    (hs : Slices p L T) (C U V : Finset K) (a b : State K) (f g : Test K)
    (hCU : Disjoint C U) (hCV : Disjoint C V) (hd : Disjoint U V)
    (hf : Inc U f) (hg : Inc V g) (hb : Binary L T U) :
    NC p L T C a b f g := by
  rcases U.eq_empty_or_nonempty with hU | hu
  · subst U
    exact fm_empty p L T C a b f g hf
  obtain ⟨k, hk, hcov⟩ := exists_pivot (a := a) (b := b) hp hs hCU hf hu
  have hkC : k ∉ C := Finset.disjoint_left.mp hCU.symm hk
  have hkV : k ∉ V := Finset.disjoint_left.mp hd hk
  refine nc_of_binary_step hp hkC (fun ω => hb ω k hk) hcov
    (hs C V a b g hCV hg k hkC hkV 0 1 (by decide)) ?_
  intro r
  have hCU' : Disjoint (insert k C) (U.erase k) :=
    Finset.disjoint_insert_left.mpr
      ⟨Finset.notMem_erase k U, Disjoint.mono_right (Finset.erase_subset k U) hCU⟩
  have hCV' : Disjoint (insert k C) V := Finset.disjoint_insert_left.mpr ⟨hkV, hCV⟩
  have hd' : Disjoint (U.erase k) V := Disjoint.mono_left (Finset.erase_subset k U) hd
  exact na hp L T hs (insert k C) (U.erase k) V
    (Function.update a k r) (Function.update b k r) (fun x => f (Function.update x k r)) g
    hCU' hCV' hd' (fm_fix_inc hf k r) hg (fun ω j hj => hb ω j (Finset.mem_erase.mp hj).2)
termination_by U.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset hk)

end Urn
