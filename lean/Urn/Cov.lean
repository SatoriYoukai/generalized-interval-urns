import Urn.Layer

noncomputable section
namespace Urn
open Finset
open scoped Classical

/- Pairing two layers in both orders avoids dividing by their masses. -/
private theorem coord_sum_le (s : Finset ℤ) (F M : ℤ → ℝ)
    (hcross : ∀ r t : ℤ, r < t → F t * M r ≤ F r * M t) :
    (∑ t ∈ s, F t * (t : ℝ)) * (∑ r ∈ s, M r) ≤
      (∑ t ∈ s, F t) * (∑ r ∈ s, M r * (r : ℝ)) := by
  let D : ℤ → ℤ → ℝ := fun t r => F t * (t : ℝ) * M r - F t * (M r * (r : ℝ))
  have pair (r t : ℤ) (hrt : r ≤ t) : D t r + D r t ≤ 0 := by
    rcases hrt.eq_or_lt with e | hlt
    · subst t
      apply le_of_eq
      dsimp only [D]
      ring
    calc
      _ = (F t * M r - F r * M t) * ((t : ℝ) - (r : ℝ)) := by
        dsimp only [D]
        ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcross r t hlt))
        (sub_nonneg.mpr (by exact_mod_cast hrt))
  have hsum : (∑ t ∈ s, ∑ r ∈ s, (D t r + D r t)) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ => Finset.sum_nonpos fun r _ => ?_
    rcases le_total r t with h | h
    · exact pair r t h
    · rw [add_comm]
      exact pair t r h
  have swap : (∑ t ∈ s, ∑ r ∈ s, D t r) = ∑ r ∈ s, ∑ t ∈ s, D t r :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hsum
  rw [← swap] at hsum
  have hD : (∑ t ∈ s, ∑ r ∈ s, D t r) ≤ 0 := by linarith only [hsum]
  apply sub_nonpos.mp
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact hD

variable {I J K : Type}

private theorem coord_of_layers (V : Test K → ℝ) (W : ℤ → Test K → ℝ)
    (f : Test K) (k : K) (s : Finset ℤ)
    (hval : ∀ g : Test K, V g = ∑ t ∈ s, W t g)
    (hmul : ∀ g : Test K, V (fun x => g x * (x k : ℝ)) = ∑ t ∈ s, W t g * (t : ℝ))
    (hcross : ∀ r t : ℤ, r < t →
      W t f * W r (fun _ => 1) ≤ W r f * W t (fun _ => 1)) :
    V (fun x => f x * (x k : ℝ)) * V (fun _ => 1) ≤
      V f * V (fun x => (x k : ℝ)) := by
  have hcoord : V (fun x => (x k : ℝ)) = ∑ t ∈ s, W t (fun _ => 1) * (t : ℝ) := by
    simpa only [one_mul] using hmul (fun _ => 1)
  rw [hmul f, hval (fun _ => 1), hval f, hcoord]
  exact coord_sum_le s (fun t => W t f) (fun t => W t (fun _ => 1)) hcross

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K]

/-- The distinguished coordinate may itself be subject to an interval restriction. -/
theorem nc_coord {p : I → J → ℝ} (_hp : Rows p) (L : I → J → K) (T : Finset I)
    (hs : Slices p L T) (C U : Finset K) (a b : State K) (f : Test K)
    (hd : Disjoint C U) (hf : Inc U f) (k : K) (hk : k ∉ U) :
    NC p L T C a b f (fun x => (x k : ℝ)) := by
  by_cases hc : k ∈ C
  · refine coord_of_layers (val p L T C a b)
      (fun t => val p L T C (Function.update a k t) (Function.update b k t))
      f k (Finset.Icc (a k) (b k))
      (fun g => val_layers_mem p L T C a b g k hc)
      (fun g => val_mul_layers_mem p L T C a b g k hc (fun t => (t : ℝ))) ?_
    intro r t hrt
    have hd' : Disjoint (C.erase k) U := Disjoint.mono_left (Finset.erase_subset k C) hd
    simpa only [Finset.insert_erase hc] using
      hs (C.erase k) U a b f hd' hf k (Finset.notMem_erase k C) hk r t hrt
  · exact coord_of_layers (val p L T C a b)
      (fun t => val p L T (insert k C) (Function.update a k t) (Function.update b k t))
      f k (Finset.Icc (0 : ℤ) (T.card : ℤ))
      (fun g => val_layers p L T C a b g k hc)
      (fun g => val_mul_layers p L T C a b g k hc (fun t => (t : ℝ)))
      (hs C U a b f hd hf k hc hk)

end Urn
