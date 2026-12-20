import Urn.Bridge
import Urn.Slices
import Urn.Intervals
import Urn.FM

/-!
The deletion comparison and the interval comparison form a single induction
on the number of active balls. The binary-coordinate argument and the
recombination then apply to arbitrary interval restrictions.
-/

noncomputable section
namespace Urn
open Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq J] in
theorem slices {p : I → J → ℝ} (hp : Rows p) (L : I → J → K) (T : Finset I) :
    Slices p L T := by
  apply slices_of_smaller hp
  intro i hi
  exact dom_of_slices hp L _ (slices hp L (T.erase i))
termination_by T.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset hi)

/-- Independent, possibly nonidentically distributed balls. Given a box of
integer counts on C, increasing functions of two disjoint sets U, V of free
counts have nonpositive covariance. The inequality is cross-multiplied,
so it also holds for zero-mass conditioning events. -/
theorem conditional_negative_association {p : I → J → ℝ} (hp : Rows p)
    (C U V : Finset J) (a b : State J) (f g : Test J)
    (hCU : Disjoint C U) (hCV : Disjoint C V) (hUV : Disjoint U V)
    (hf : Inc U f) (hg : Inc V g) :
    NC p (fun _ j => j) univ C a b f g := by
  refine bridge hp ?_ C U V a b f g hCU hCV hUV hf hg
  intro L C' U' V' a' b' f' g' hp'
  exact na hp' L univ (slices hp' L univ) C' U' V' a' b' f' g'

end Urn

