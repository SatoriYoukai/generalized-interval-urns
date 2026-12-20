import Urn.Basic

/-!
# Deleting an active ball

The configuration still records every ball after deletion. Only the active set
changes. Swapping one coordinate with an independent copy lets us separate out
the chosen row, including when some entries vanish.
-/

noncomputable section
namespace Urn
open Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K]

omit [Fintype J] in
private theorem wt_swap (p : I → J → ℝ) (i : I) (ω : I → J) (j : J) :
    p i (ω i) * wt p (Function.update ω i j) = p i j * wt p ω := by
  have h :
      (∏ l ∈ univ.erase i, p l (Function.update ω i j l)) =
        ∏ l ∈ univ.erase i, p l (ω l) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  unfold wt
  rw [← Finset.prod_erase_mul univ (fun l => p l (Function.update ω i j l)) (mem_univ i),
    ← Finset.prod_erase_mul univ (fun l => p l (ω l)) (mem_univ i),
    h, Function.update_self]
  ring

private theorem resample {p : I → J → ℝ} (hp : Rows p) (i : I) (F : (I → J) → ℝ) :
    (∑ ω, wt p ω * F ω) =
      ∑ j, p i j * ∑ ω, wt p ω * F (Function.update ω i j) := by
  let σ : J × (I → J) → J × (I → J) := fun z => (z.2 i, Function.update z.2 i z.1)
  have hσ : Function.Involutive σ := by
    rintro ⟨j, ω⟩
    simp [σ]
  let G : J × (I → J) → ℝ := fun z => p i z.1 * (wt p z.2 * F z.2)
  calc
    _ = ∑ z, G z := by
      rw [Fintype.sum_prod_type]
      simp only [G, ← Finset.mul_sum, ← Finset.sum_mul, hp.2 i, one_mul]
    _ = ∑ z, G (σ z) := (hσ.bijective.sum_comp G).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [G, σ]
      rw [← mul_assoc, wt_swap, mul_assoc]

omit [Fintype I] [Fintype J] in
private theorem load_reinsert (L : I → J → K) (T : Finset I) (i : I)
    (hi : i ∈ T) (ω : I → J) (j : J) :
    load L T (Function.update ω i j) = load L (T.erase i) ω + unitVec (L i j) := by
  funext k
  simp only [load, Pi.add_apply]
  rw [← Finset.sum_erase_add T _ hi, Function.update_self]
  refine congrArg (· + unitVec (L i j) k) (Finset.sum_congr rfl fun l hl => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

omit [DecidableEq K] in
private theorem hit_shift (C : Finset K) (a b x u : State K) :
    hit C a b (x + u) ↔ hit C (a - u) (b - u) x := by
  simp only [hit, Pi.add_apply, Pi.sub_apply, sub_le_iff_le_add, le_sub_iff_add_le]

private def gated (C : Finset K) (a b : State K) (f : Test K) (x : State K) : ℝ :=
  if hit C a b x then f x else 0

private theorem marked_erase {p : I → J → ℝ} (hp : Rows p) (L : I → J → K)
    (T : Finset I) (C : Finset K) (a b : State K) (f : Test K)
    (i : I) (hi : i ∈ T) (g : J → ℝ) :
    (∑ ω, wt p ω * (g (ω i) * gated C a b f (load L T ω))) =
      ∑ j, (g j * p i j) * val p L (T.erase i) C
        (a - unitVec (L i j)) (b - unitVec (L i j)) (fun x => f (x + unitVec (L i j))) := by
  rw [resample hp i (fun ω => g (ω i) * gated C a b f (load L T ω))]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold val
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Function.update_self, load_reinsert L T i hi]
  simp only [gated, hit_shift]
  split <;> ring

/-- Decompose according to the destination of any fixed active ball. -/
theorem val_erase {p : I → J → ℝ} (hp : Rows p) (L : I → J → K)
    (T : Finset I) (C : Finset K) (a b : State K) (f : Test K) (i : I) (hi : i ∈ T) :
    val p L T C a b f =
      ∑ j, p i j * val p L (T.erase i) C (a - unitVec (L i j)) (b - unitVec (L i j))
        (fun x => f (x + unitVec (L i j))) := by
  simpa only [val, gated, one_mul, mul_ite, mul_zero] using
    marked_erase hp L T C a b f i hi (fun _ => 1)

/-- On an exact level, mark one of the balls in bin k and sum over its identity. -/
theorem val_erase_level {p : I → J → ℝ} (hp : Rows p) (L : I → J → K)
    (T : Finset I) (C : Finset K) (a b : State K) (f : Test K)
    (k : K) (hk : k ∈ C) (hab : a k = b k) :
    (a k : ℝ) * val p L T C a b f =
      ∑ i ∈ T, (∑ j, if L i j = k then p i j else 0) *
        val p L (T.erase i) C (a - unitVec k) (b - unitVec k)
          (fun x => f (x + unitVec k)) := by
  let g : I → J → ℝ := fun i j => if L i j = k then 1 else 0
  have hcount (ω : I → J) : (load L T ω k : ℝ) = ∑ i ∈ T, g i (ω i) := by
    unfold load
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : L i (ω i) = k
    · simp [unitVec, g, h]
    · simp [unitVec, g, h, Ne.symm h]
  calc
    _ = ∑ ω : I → J, ∑ i ∈ T, wt p ω * (g i (ω i) * gated C a b f (load L T ω)) := by
      unfold val
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← hcount ω]
      by_cases h : hit C a b (load L T ω)
      · have heq : a k = load L T ω k :=
          le_antisymm (h k hk).1 ((h k hk).2.trans hab.ge)
        simp only [gated, if_pos h, heq]
        ring
      · simp [gated, h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [marked_erase hp L T C a b f i hi (g i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : L i j = k <;> simp [g, h]

end Urn
