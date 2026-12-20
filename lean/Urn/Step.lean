import Urn.Layer

noncomputable section
namespace Urn
open Finset
open scoped Classical

/- After multiplication by the two masses, the NC deficit is the sum of the
two within-layer deficits (with positive coefficients) and a product of the
oppositely oriented differences of the conditional means. -/
private theorem two_layer_algebra {m₀ m₁ f₀ f₁ g₀ g₁ q₀ q₁ : ℝ}
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (hf : (f₀ + f₁) * m₁ ≤ f₁ * (m₀ + m₁)) (hg : g₁ * m₀ ≤ g₀ * m₁)
    (h₀ : q₀ * m₀ ≤ f₀ * g₀) (h₁ : q₁ * m₁ ≤ f₁ * g₁) :
    (q₀ + q₁) * (m₀ + m₁) ≤ (f₀ + f₁) * (g₀ + g₁) := by
  have hm := (add_pos hm₀ hm₁).le
  suffices h : 0 ≤ m₀ * m₁ *
      ((f₀ + f₁) * (g₀ + g₁) - (q₀ + q₁) * (m₀ + m₁)) by
    by_contra! hlt
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (mul_pos hm₀ hm₁) (sub_neg.mpr hlt))
  calc
    0 ≤ (m₀ + m₁) * m₁ * (f₀ * g₀ - q₀ * m₀) +
        (m₀ + m₁) * m₀ * (f₁ * g₁ - q₁ * m₁) +
        (f₁ * (m₀ + m₁) - (f₀ + f₁) * m₁) * (g₀ * m₁ - g₁ * m₀) :=
      add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hm hm₁.le) (sub_nonneg.mpr h₀))
          (mul_nonneg (mul_nonneg hm hm₀.le) (sub_nonneg.mpr h₁)))
        (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg))
    _ = _ := by ring

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K]
  {p : I → J → ℝ} {L : I → J → K} {T : Finset I} {C : Finset K}
  {a b : State K} {f g : Test K} {k : K}

/-- Recombine the two fibres of a binary coordinate. The second sign is in
the cross-multiplied form supplied directly by `Slices`. The recursive test
in `hn` fixes the coordinate, so its support can omit `k`. -/
theorem nc_of_binary_step (hp : Rows p) (hk : k ∉ C)
    (hb : ∀ ω, load L T ω k = 0 ∨ load L T ω k = 1)
    (hf : val p L T C a b f * val p L T C a b (fun x => (x k : ℝ)) ≤
      val p L T C a b (fun x => f x * (x k : ℝ)) * mass p L T C a b)
    (hg :
      let V := fun (r : ℤ) (u : Test K) =>
        val p L T (insert k C) (Function.update a k r) (Function.update b k r) u
      V 1 g * V 0 (fun _ => 1) ≤ V 0 g * V 1 (fun _ => 1))
    (hn : ∀ r : ℤ, NC p L T (insert k C) (Function.update a k r) (Function.update b k r)
      (fun x => f (Function.update x k r)) g) :
    NC p L T C a b f g := by
  let V := fun (r : ℤ) (u : Test K) =>
    val p L T (insert k C) (Function.update a k r) (Function.update b k r) u
  have hsplit (u : Test K) : val p L T C a b u = V 0 u + V 1 u := by
    simp only [V, val]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ω _
    rcases hb ω with h | h <;> simp [layer_hit_eq hk, h]
  have hcoord (u : Test K) :
      val p L T C a b (fun x => u x * (x k : ℝ)) = V 1 u := by
    simp only [V, val]
    refine Finset.sum_congr rfl ?_
    intro ω _
    rcases hb ω with h | h <;> simp [layer_hit_eq hk, h]
  have hx : val p L T C a b (fun x => (x k : ℝ)) = V 1 (fun _ => 1) := by
    simpa only [one_mul] using hcoord (fun _ => 1)
  have hfreeze (r : ℤ) (w : ℝ → State K → ℝ) :
      V r (fun x => w (f (Function.update x k r)) x) = V r (fun x => w (f x) x) := by
    simp only [V, val]
    refine Finset.sum_congr rfl ?_
    intro ω _
    by_cases hh : hit (insert k C) (Function.update a k r) (Function.update b k r) (load L T ω)
    · have he := ((layer_hit_eq hk a b (load L T ω) r).mp hh).1
      have hu : Function.update (load L T ω) k r = load L T ω := by
        funext i
        by_cases hi : i = k
        · subst i
          simpa using he.symm
        · simp [hi]
      simp only [if_pos hh, hu]
    · simp only [if_neg hh]
  have hnc (r : ℤ) :
      V r (fun x => f x * g x) * V r (fun _ => 1) ≤ V r f * V r g := by
    have h := hn r
    change V r (fun x => f (Function.update x k r) * g x) * V r (fun _ => 1) ≤
      V r (fun x => f (Function.update x k r)) * V r g at h
    rw [hfreeze r (fun z x => z * g x), hfreeze r (fun z _ => z)] at h
    exact h
  have hm (r : ℤ) : 0 ≤ V r (fun _ => 1) :=
    mass_nonneg hp L T (insert k C) (Function.update a k r) (Function.update b k r)
  have hz (r : ℤ) (hr : V r (fun _ => 1) = 0) (u : Test K) : V r u = 0 :=
    val_zero_of_mass_zero (L := L) (T := T) (C := insert k C)
      (a := Function.update a k r) (b := Function.update b k r) hp hr u
  simp only [NC, mass, hsplit]
  rcases (hm 0).eq_or_lt with h₀ | h₀
  · simp only [hz 0 h₀.symm, zero_add]
    exact hnc 1
  rcases (hm 1).eq_or_lt with h₁ | h₁
  · simp only [hz 1 h₁.symm, add_zero]
    exact hnc 0
  rw [hcoord f, hx] at hf
  simp only [mass, hsplit] at hf
  exact two_layer_algebra h₀ h₁ hf hg (hnc 0) (hnc 1)

end Urn
