import Urn.Layer

noncomputable section
namespace Urn
open Finset
open scoped Classical

/- Summing the cross inequalities on a rectangle does not require any
   positivity assumptions on the separate layers. -/
private theorem separated_sums (F M : ℤ → ℝ)
    (h : ∀ i j : ℤ, i < j → F j * M i ≤ F i * M j)
    (A B : Finset ℤ) (hsep : ∀ i ∈ A, ∀ j ∈ B, i < j) :
    (∑ j ∈ B, F j) * (∑ i ∈ A, M i) ≤ (∑ i ∈ A, F i) * (∑ j ∈ B, M j) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i j (hsep i hi j hj)

/- Decompose the product into A × (B \ S), (A \ S) × S and S × S,
   where S is the common part. The last rectangle cancels. -/
private theorem interval_sums (F M : ℤ → ℝ)
    (h : ∀ i j : ℤ, i < j → F j * M i ≤ F i * M j)
    {s t u v : ℤ} (hs : s ≤ u) (ht : t ≤ v) :
    (∑ j ∈ Finset.Icc u v, F j) * (∑ i ∈ Finset.Icc s t, M i) ≤
      (∑ i ∈ Finset.Icc s t, F i) * (∑ j ∈ Finset.Icc u v, M j) := by
  let A := Finset.Icc s t
  let B := Finset.Icc u v
  let S := A ∩ B
  have hA : S ⊆ A := fun _ hx => (Finset.mem_inter.mp hx).1
  have hB : S ⊆ B := fun _ hx => (Finset.mem_inter.mp hx).2
  have splitA (g : ℤ → ℝ) :
      (∑ i ∈ A \ S, g i) + (∑ i ∈ S, g i) = ∑ i ∈ A, g i := Finset.sum_sdiff hA
  have splitB (g : ℤ → ℝ) :
      (∑ j ∈ B \ S, g j) + (∑ j ∈ S, g j) = ∑ j ∈ B, g j := Finset.sum_sdiff hB
  rw [← splitB F, ← splitB M, add_mul, mul_add]
  refine add_le_add (separated_sums F M h A (B \ S) ?_) ?_
  · intro i hi j hj
    obtain ⟨hjB, hjS⟩ := Finset.mem_sdiff.mp hj
    apply lt_of_not_ge
    intro hji
    exact hjS (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hs.trans (Finset.mem_Icc.mp hjB).1, hji.trans (Finset.mem_Icc.mp hi).2⟩, hjB⟩)
  · rw [← splitA F, ← splitA M, mul_add, add_mul]
    refine add_le_add (separated_sums F M h (A \ S) S ?_) le_rfl
    intro i hi j hj
    obtain ⟨hiA, hiS⟩ := Finset.mem_sdiff.mp hi
    apply lt_of_not_ge
    intro hji
    exact hiS (Finset.mem_inter.mpr ⟨hiA, Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (hB hj)).1.trans hji, (Finset.mem_Icc.mp hiA).2.trans ht⟩⟩)

variable {K : Type} [DecidableEq K]

private theorem same_endpoint (x : State K) (k : K) : Function.update x k (x k) = x := by
  funext i
  by_cases h : i = k
  · subst i
    rw [Function.update_self]
  · rw [Function.update_of_ne h]

/- Change a vector one coordinate at a time inside a region of positive mass. -/
private theorem endpoint_chain [Fintype K] (x y : State K) (hxy : x ≤ y)
    (F M : State K → ℝ) (hpos : ∀ z, x ≤ z → z ≤ y → 0 < M z)
    (hstep : ∀ (z : State K) (k : K) (t : ℤ), z k ≤ t →
      F (Function.update z k t) * M z ≤ F z * M (Function.update z k t)) :
    F y / M y ≤ F x / M x := by
  let mix (A : Finset K) : State K := fun i => if i ∈ A then y i else x i
  have hx (A : Finset K) : x ≤ mix A := by
    intro i
    by_cases hi : i ∈ A
    · simpa only [mix, if_pos hi] using hxy i
    · simp [mix, hi]
  have hy (A : Finset K) : mix A ≤ y := by
    intro i
    by_cases hi : i ∈ A
    · simp [mix, hi]
    · simpa only [mix, if_neg hi] using hxy i
  have hm (A : Finset K) := hpos (mix A) (hx A) (hy A)
  have aux (A : Finset K) : F (mix A) / M (mix A) ≤ F x / M x := by
    induction A using Finset.induction_on with
    | empty => simp [mix]
    | @insert k A _ ih =>
      have he : mix (insert k A) = Function.update (mix A) k (y k) := by
        funext i
        by_cases hi : i = k
        · subst i
          simp [mix]
        · simp [mix, hi]
      refine le_trans ((div_le_div_iff₀ (hm (insert k A)) (hm A)).mpr ?_) ih
      rw [he]
      exact hstep (mix A) k (y k) (hy A k)
  simpa [mix] using aux Finset.univ

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

private theorem widen_mass {p : I → J → ℝ} (hp : Rows p) (L : I → J → K)
    (T : Finset I) (C : Finset K) (a b u v : State K) (hl : u ≤ a) (hr : b ≤ v) :
    mass p L T C a b ≤ mass p L T C u v := by
  unfold mass val
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hx : hit C a b (load L T ω)
  · have hy : hit C u v (load L T ω) := fun i hi =>
      ⟨(hl i).trans (hx i hi).1, (hx i hi).2.trans (hr i)⟩
    rw [if_pos hx, if_pos hy]
  · rw [if_neg hx]
    split
    · simpa only [mul_one] using wt_nonneg hp ω
    · exact le_rfl

private theorem endpoint_step {p : I → J → ℝ} (L : I → J → K) (T : Finset I)
    (hs : Slices p L T) (C U : Finset K) (a b : State K) (f : Test K)
    (hd : Disjoint C U) (hf : Inc U f) (k : K) (u v : ℤ)
    (hu : a k ≤ u) (hv : b k ≤ v) :
    val p L T C (Function.update a k u) (Function.update b k v) f * mass p L T C a b ≤
      val p L T C a b f * mass p L T C (Function.update a k u) (Function.update b k v) := by
  by_cases hk : k ∈ C
  · have hd' : Disjoint (C.erase k) U := Disjoint.mono_left (Finset.erase_subset k C) hd
    have hkU : k ∉ U := Finset.disjoint_left.mp hd hk
    let W := fun r => val p L T C (Function.update a k r) (Function.update b k r)
    have ht (g : Test K) :
        val p L T C (Function.update a k u) (Function.update b k v) g =
          ∑ r ∈ Finset.Icc u v, W r g := by
      simpa only [Finset.insert_erase hk] using
        val_insert_layers p L T (C.erase k) a b g k (Finset.notMem_erase k C) u v
    unfold mass
    rw [ht f, ht (fun _ => 1), val_layers_mem p L T C a b f k hk,
      val_layers_mem p L T C a b (fun _ => 1) k hk]
    refine interval_sums (fun r => W r f) (fun r => W r (fun _ => 1)) ?_ hu hv
    intro i j hij
    simpa only [Finset.insert_erase hk] using
      hs (C.erase k) U a b f hd' hf k (Finset.notMem_erase k C) hkU i j hij
  · have he (x : State K) :
        hit C (Function.update a k u) (Function.update b k v) x ↔ hit C a b x := by
      unfold hit
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      have hne : i ≠ k := fun h => hk (h ▸ hi)
      simp only [Function.update_of_ne hne]
    unfold mass val
    simp only [he, le_refl]

/-- Exact-layer domination implies domination for arbitrary ordered interval
    endpoints. First raise the upper endpoints, then the lower endpoints.
    Every intermediate box contains at least one of the original two boxes. -/
theorem dom_of_slices [Fintype K] {p : I → J → ℝ} (hp : Rows p)
    (L : I → J → K) (T : Finset I) (hs : Slices p L T) : Dom p L T := by
  intro C U a b a' b' f hd hf ha hb
  rcases (mass_nonneg hp L T C a b).eq_or_lt with h | h
  · rw [val_zero_of_mass_zero hp h.symm f, ← h, zero_mul, mul_zero]
  rcases (mass_nonneg hp L T C a' b').eq_or_lt with h' | h'
  · rw [val_zero_of_mass_zero hp h'.symm f, ← h', zero_mul, mul_zero]
  apply (div_le_div_iff₀ h' h).mp
  refine le_trans (b := val p L T C a b' f / mass p L T C a b') ?_ ?_
  · refine endpoint_chain a a' ha (fun z => val p L T C z b' f)
      (fun z => mass p L T C z b') ?_ ?_
    · intro z _ hz
      exact lt_of_lt_of_le h' (widen_mass hp L T C a' b' z b' hz le_rfl)
    · intro z k t ht
      have hstep := endpoint_step L T hs C U z b' f hd hf k t (b' k) ht le_rfl
      rw [same_endpoint] at hstep
      exact hstep
  · refine endpoint_chain b b' hb (fun z => val p L T C a z f)
      (fun z => mass p L T C a z) ?_ ?_
    · intro z hz _
      exact lt_of_lt_of_le h (widen_mass hp L T C a b a z le_rfl hz)
    · intro z k t ht
      have hstep := endpoint_step L T hs C U a z f hd hf k (a k) t le_rfl ht
      rw [same_endpoint] at hstep
      exact hstep

end Urn
