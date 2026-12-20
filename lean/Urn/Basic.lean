import Mathlib

noncomputable section
namespace Urn
open Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

abbrev State (K : Type) := K → ℤ
abbrev Test (K : Type) := State K → ℝ

def Inc (U : Finset K) (f : Test K) : Prop :=
  ∀ x y, (∀ k ∈ U, x k ≤ y k) → f x ≤ f y

def hit (C : Finset K) (a b x : State K) : Prop :=
  ∀ k ∈ C, a k ≤ x k ∧ x k ≤ b k

def unitVec (k : K) : State K := fun u => if u = k then 1 else 0

def load (L : I → J → K) (T : Finset I) (ω : I → J) : State K :=
  fun u => ∑ i ∈ T, unitVec (L i (ω i)) u

def wt (p : I → J → ℝ) (ω : I → J) := ∏ i, p i (ω i)

def Rows (p : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1)

def val (p : I → J → ℝ) (L : I → J → K) (T : Finset I)
    (C : Finset K) (a b : State K) (f : Test K) : ℝ :=
  ∑ ω : I → J, if hit C a b (load L T ω) then wt p ω * f (load L T ω) else 0

abbrev mass (p : I → J → ℝ) (L : I → J → K) (T : Finset I)
    (C : Finset K) (a b : State K) : ℝ := val p L T C a b (fun _ => 1)

def Dom (p : I → J → ℝ) (L : I → J → K) (T : Finset I) : Prop :=
  ∀ (C U : Finset K) (a b a' b' : State K) (f : Test K), Disjoint C U → Inc U f →
    a ≤ a' → b ≤ b' →
    val p L T C a' b' f * mass p L T C a b ≤ val p L T C a b f * mass p L T C a' b'

def Slices (p : I → J → ℝ) (L : I → J → K) (T : Finset I) : Prop :=
  ∀ (C U : Finset K) (a b : State K) (f : Test K), Disjoint C U → Inc U f →
    ∀ k, k ∉ C → k ∉ U → ∀ s t : ℤ, s < t →
    let V := fun (r : ℤ) (g : Test K) =>
      val p L T (insert k C) (Function.update a k r) (Function.update b k r) g
    V t f * V s (fun _ => 1) ≤ V s f * V t (fun _ => 1)

def NC (p : I → J → ℝ) (L : I → J → K) (T : Finset I) (C : Finset K)
    (a b : State K) (f g : Test K) : Prop :=
  val p L T C a b (fun x => f x * g x) * mass p L T C a b ≤
    val p L T C a b f * val p L T C a b g

def Binary (L : I → J → K) (T : Finset I) (U : Finset K) : Prop :=
  ∀ (ω : I → J) k, k ∈ U → load L T ω k = 0 ∨ load L T ω k = 1

omit [DecidableEq I] [DecidableEq J] in
theorem wt_nonneg {p : I → J → ℝ} (hp : Rows p) (ω : I → J) : 0 ≤ wt p ω :=
  Finset.prod_nonneg fun i _ => hp.1 i _

omit [Fintype K] [DecidableEq J] in
theorem mass_nonneg {p : I → J → ℝ} (hp : Rows p) (L : I → J → K) (T : Finset I)
    (C : Finset K) (a b : State K) : 0 ≤ mass p L T C a b := by
  unfold mass val
  refine Finset.sum_nonneg fun ω _ => ?_
  split
  · simpa only [mul_one] using wt_nonneg hp ω
  · exact le_rfl

end Urn


