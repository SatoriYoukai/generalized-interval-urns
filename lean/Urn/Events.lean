import Urn.Main

/-! Interval-valued observations and the event form of conditional negative association. -/
noncomputable section
namespace Urn
open Finset
open scoped Classical

/-- Only the finite prefix through index k is used in each coordinate. -/
structure Cutpoints (J : Type) (m : ℕ) where
  k : J → ℕ
  c : J → ℕ → ℤ
  pos : ∀ j, 0 < k j
  zero : ∀ j, c j 0 = 0
  top : ∀ j, c j (k j) = (m : ℤ) + 1
  strict : ∀ j r s, r < s → s ≤ k j → c j r < c j s

variable {I J : Type} {m : ℕ}

def code (d : Cutpoints J m) (x : State J) (j : J) : ℕ :=
  Nat.findGreatest (fun r => d.c j r ≤ x j) (d.k j)

/-- On nonnegative loads and valid indices the observation has the required half-open fibers. -/
theorem code_eq (d : Cutpoints J m) (x : State J) (j : J) {r : ℕ}
    (hx : 0 ≤ x j) (hr : r < d.k j) :
    code d x j = r ↔ d.c j r ≤ x j ∧ x j ≤ d.c j (r+1) - 1 := by
  unfold code
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨_, h, h'⟩
    refine ⟨?_, ?_⟩
    · by_cases hz : r = 0
      · rw [hz, d.zero]
        exact hx
      · exact h hz
    · have ht : ¬d.c j (r+1) ≤ x j := h' (Nat.lt_succ_self r) hr
      omega
  · rintro ⟨h, h'⟩
    refine ⟨hr.le, fun _ => h, ?_⟩
    intro n hn hn' hl
    by_cases he : n = r + 1
    · subst n
      omega
    · have hlt := d.strict j (r+1) n (by omega) hn'
      omega

def Upper (U : Finset J) (A : Set (J → ℕ)) : Prop :=
  ∀ x y, (∀ j ∈ U, x j ≤ y j) → x ∈ A → y ∈ A

def testEvent (d : Cutpoints J m) (A : Set (J → ℕ)) : Test J :=
  fun x => if code d x ∈ A then 1 else 0

private theorem test_inc (d : Cutpoints J m) {U : Finset J} {A : Set (J → ℕ)}
    (h : Upper U A) : Inc U (testEvent d A) := by
  intro x y hxy
  have hle : ∀ j ∈ U, code d x j ≤ code d y j := by
    intro j hj
    exact Nat.findGreatest_mono_left (fun _ hr => le_trans hr (hxy j hj)) _
  unfold testEvent
  by_cases hx : code d x ∈ A
  · simp only [if_pos hx, if_pos (h _ _ hle hx), le_refl]
  · rw [if_neg hx]
    split <;> norm_num

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Joint probability of A and the prescribed observations z on C. -/
def joint (p : I → J → ℝ) (d : Cutpoints J (Fintype.card I))
    (C : Finset J) (z : J → ℕ) (A : Set (J → ℕ)) : ℝ :=
  ∑ ω : I → J,
    let X := code d (load (fun _ j => j) univ ω)
    if (∀ j ∈ C, X j = z j) ∧ X ∈ A then wt p ω else 0

private theorem joint_val (p : I → J → ℝ) (d : Cutpoints J (Fintype.card I))
    (C : Finset J) (z : J → ℕ) (hz : ∀ j ∈ C, z j < d.k j) (A : Set (J → ℕ)) :
    joint p d C z A = val p (fun _ j => j) univ C
      (fun j => d.c j (z j)) (fun j => d.c j (z j + 1) - 1) (testEvent d A) := by
  unfold joint val
  refine Finset.sum_congr rfl fun ω _ => ?_
  let x : State J := load (fun _ j => j) univ ω
  have hx (j : J) : 0 ≤ x j := by
    refine Finset.sum_nonneg fun i _ => ?_
    unfold unitVec
    split <;> norm_num
  have he : (∀ j ∈ C, code d x j = z j) ↔
      hit C (fun j => d.c j (z j)) (fun j => d.c j (z j + 1) - 1) x :=
    forall_congr' fun j => forall_congr' fun hj => code_eq d x j (hx j) (hz j hj)
  change (if (∀ j ∈ C, code d x j = z j) ∧ code d x ∈ A then wt p ω else 0) =
    if hit C (fun j => d.c j (z j)) (fun j => d.c j (z j + 1) - 1) x
    then wt p ω * testEvent d A x else 0
  simp only [he, testEvent]
  split_ifs <;> simp_all

/-- The event formulation, including arbitrary finite interval partitions. -/
theorem interval_cna {p : I → J → ℝ} (hp : Rows p) (d : Cutpoints J (Fintype.card I))
    (C U V : Finset J) (z : J → ℕ) (hz : ∀ j ∈ C, z j < d.k j)
    (A B : Set (J → ℕ)) (hCU : Disjoint C U) (hCV : Disjoint C V)
    (hUV : Disjoint U V) (hA : Upper U A) (hB : Upper V B)
    (hpos : 0 < joint p d C z Set.univ) :
    joint p d C z (A ∩ B) / joint p d C z Set.univ ≤
      (joint p d C z A / joint p d C z Set.univ) *
      (joint p d C z B / joint p d C z Set.univ) := by
  have h := conditional_negative_association hp C U V (fun j => d.c j (z j))
    (fun j => d.c j (z j + 1) - 1) (testEvent d A) (testEvent d B) hCU hCV hUV
    (test_inc d hA) (test_inc d hB)
  have hprod : testEvent d (A ∩ B) = fun x => testEvent d A x * testEvent d B x := by
    funext x
    by_cases ha : code d x ∈ A <;> by_cases hb : code d x ∈ B <;>
      simp [testEvent, ha, hb]
  have hall : testEvent d Set.univ = fun _ => 1 := by
    funext x
    simp [testEvent]
  have hcross : joint p d C z (A ∩ B) * joint p d C z Set.univ ≤
      joint p d C z A * joint p d C z B := by
    simp only [joint_val p d C z hz, hprod, hall]
    exact h
  rw [div_mul_div_comm, div_le_div_iff₀ hpos (mul_pos hpos hpos), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcross hpos.le

end Urn
