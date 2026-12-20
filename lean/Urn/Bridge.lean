import Urn.Basic

/-!
Keep the conditioned bins as single labels and split every other bin into
one label per ball. The underlying assignments and their weights stay fixed.
-/

noncomputable section
namespace Urn
open Finset
open scoped Classical

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I]

private def splitLabel (C : Finset J) (i : I) (j : J) : J ⊕ (I × J) :=
  if j ∈ C then .inl j else .inr (i, j)

private def keptBins (C : Finset J) : Finset (J ⊕ (I × J)) :=
  C.image Sum.inl

private def splitBins (U : Finset J) : Finset (J ⊕ (I × J)) :=
  ((univ : Finset I) ×ˢ U).image Sum.inr

private def keptBound (a : State J) : State (J ⊕ (I × J)) :=
  Sum.elim a (fun _ => 0)

private def recombine (C : Finset J) (x : State (J ⊕ (I × J))) : State J :=
  fun j => if j ∈ C then x (.inl j) else ∑ i, x (.inr (i, j))

private theorem kept_split_disjoint (C U : Finset J) :
    Disjoint (keptBins (I := I) C) (splitBins U) := by
  refine Finset.disjoint_left.mpr ?_
  intro k hk hu
  obtain ⟨j, _, rfl⟩ := mem_image.mp hk
  obtain ⟨ij, _, he⟩ := mem_image.mp hu
  cases he

private theorem split_disjoint {U V : Finset J} (hd : Disjoint U V) :
    Disjoint (splitBins (I := I) U) (splitBins V) := by
  refine Finset.disjoint_left.mpr ?_
  intro k hu hv
  obtain ⟨ij, hij, rfl⟩ := mem_image.mp hu
  obtain ⟨ij', hij', he⟩ := mem_image.mp hv
  have eq : ij' = ij := Sum.inr.inj he
  subst ij'
  exact Finset.disjoint_left.mp hd (mem_product.mp hij).2 (mem_product.mp hij').2

private theorem kept_load (C : Finset J) (ω : I → J) (j : J) (hj : j ∈ C) :
    load (splitLabel C) univ ω (.inl j) = load (fun _ j => j) univ ω j := by
  unfold load
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hw : ω i ∈ C
  · simp [unitVec, splitLabel, hw]
  · have hne : j ≠ ω i := fun h => hw (h ▸ hj)
    simp [unitVec, splitLabel, hw, hne]

private theorem split_load (C : Finset J) (ω : I → J) (i : I) (j : J) (hj : j ∉ C) :
    load (splitLabel C) univ ω (.inr (i, j)) = unitVec (ω i) j := by
  unfold load
  rw [Finset.sum_eq_single_of_mem i (mem_univ i)]
  · by_cases he : j = ω i
    · have hw : ω i ∉ C := he ▸ hj
      simp [unitVec, splitLabel, he, hw]
    · by_cases hw : ω i ∈ C <;> simp [unitVec, splitLabel, hw, he]
  · intro k _ hki
    by_cases hw : ω k ∈ C <;> simp [unitVec, splitLabel, hw, Ne.symm hki]

private theorem recombine_load (C : Finset J) (ω : I → J) :
    recombine C (load (splitLabel C) univ ω) = load (fun _ j => j) univ ω := by
  funext j
  unfold recombine
  by_cases hj : j ∈ C
  · rw [if_pos hj]
    exact kept_load C ω j hj
  · rw [if_neg hj]
    change (∑ i, load (splitLabel C) univ ω (.inr (i, j))) = ∑ i, unitVec (ω i) j
    exact Finset.sum_congr rfl fun i _ => split_load C ω i j hj

private theorem split_binary {C U : Finset J} (hd : Disjoint C U) :
    Binary (splitLabel (I := I) C) univ (splitBins U) := by
  intro ω k hk
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hk
  have hj : j ∉ C := fun h => Finset.disjoint_left.mp hd h (mem_product.mp hij).2
  rw [split_load C ω i j hj]
  unfold unitVec
  split <;> simp

private theorem recombine_inc {C U : Finset J} {f : Test J}
    (hd : Disjoint C U) (hf : Inc U f) :
    Inc (splitBins (I := I) U) (fun x => f (recombine C x)) := by
  intro x y hxy
  apply hf
  intro j hj
  have hn : j ∉ C := fun h => Finset.disjoint_left.mp hd h hj
  simp only [recombine, if_neg hn]
  refine Finset.sum_le_sum ?_
  intro i hi
  exact hxy (.inr (i, j)) (mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩)

private theorem kept_hit (C : Finset J) (a b : State J) (ω : I → J) :
    hit (keptBins C) (keptBound a) (keptBound b) (load (splitLabel C) univ ω) ↔
      hit C a b (load (fun _ j => j) univ ω) := by
  constructor
  · intro h j hj
    have hh := h (.inl j) (mem_image.mpr ⟨j, hj, rfl⟩)
    rw [kept_load C ω j hj] at hh
    exact hh
  · intro h k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    rw [kept_load C ω j hj]
    exact h j hj

variable [Fintype J]

private theorem recombine_val (p : I → J → ℝ) (C : Finset J) (a b : State J) (f : Test J) :
    val p (splitLabel C) univ (keptBins C) (keptBound a) (keptBound b)
      (fun x => f (recombine C x)) = val p (fun _ j => j) univ C a b f := by
  unfold val
  refine Finset.sum_congr rfl ?_
  intro ω _
  simp only [kept_hit, recombine_load]

/-- The binary-coordinate negative association theorem needed on the enlarged label set. -/
def SplitNA (p : I → J → ℝ) : Prop :=
  ∀ (L : I → J → J ⊕ (I × J)) (C U V : Finset (J ⊕ (I × J)))
    (a b : State (J ⊕ (I × J))) (f g : Test (J ⊕ (I × J))),
    Rows p → Disjoint C U → Disjoint C V → Disjoint U V → Inc U f → Inc V g →
    Binary L univ U → NC p L univ C a b f g

/-- Transfer the inequality to ordinary bin counts, keeping all interval constraints. -/
theorem bridge {p : I → J → ℝ} (hp : Rows p) (hna : SplitNA p)
    (C U V : Finset J) (a b : State J) (f g : Test J)
    (hCU : Disjoint C U) (hCV : Disjoint C V) (hUV : Disjoint U V)
    (hf : Inc U f) (hg : Inc V g) :
    NC p (fun _ j => j) univ C a b f g := by
  unfold NC mass
  rw [← recombine_val p C a b (fun x => f x * g x), ← recombine_val p C a b (fun _ => 1),
    ← recombine_val p C a b f, ← recombine_val p C a b g]
  exact hna (splitLabel C) (keptBins C) (splitBins U) (splitBins V)
    (keptBound a) (keptBound b) (fun x => f (recombine C x)) (fun x => g (recombine C x))
    hp (kept_split_disjoint C U) (kept_split_disjoint C V) (split_disjoint hUV)
    (recombine_inc hCU hf) (recombine_inc hCV hg) (split_binary hCU)

end Urn
