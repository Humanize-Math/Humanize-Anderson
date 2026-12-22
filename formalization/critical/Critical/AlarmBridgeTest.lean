import Critical.StripAlong

/-! Continuity of a parameter-dependent observation can be checked on
real subsets. We use this to reuse the fixed-mesh operator continuity
theorem on a two-dimensional strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open Set Topology Filter
set_option maxHeartbeats 370000

private def mark (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem mark_pos (n : ℕ) : 0 < mark n := by unfold mark; positivity

private theorem mark_inv (n : ℕ) : (mark n)⁻¹ = (n:ℝ)+1 := inv_inv _

private theorem mark_zero : Tendsto mark atTop (𝓝 0) :=
  (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (g := fun n => (n:ℝ)+1)
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

private theorem mark_inj : Function.Injective mark := by
  intro i j h
  have he := congrArg (fun x : ℝ => x⁻¹) h
  rw [show (fun x : ℝ => x⁻¹) (mark i) = (i:ℝ)+1 from mark_inv i,
    show (fun x : ℝ => x⁻¹) (mark j) = (j:ℝ)+1 from mark_inv j] at he
  exact_mod_cast add_right_cancel he

private theorem real_trace {X : Type*} [TopologicalSpace X] {u : ℕ → X}
    {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ f : ℝ → X, f 0 = x ∧ (∀ n, f (mark n) = u n) ∧
      ContinuousOn f (Insert.insert 0 (Set.range mark)) := by
  let f (z : ℝ) := if z = 0 then x else u (Function.invFun mark z)
  have he (n : ℕ) : f (mark n) = u n := by
    unfold f
    rw [if_neg (mark_pos n).ne',Function.leftInverse_invFun mark_inj n]
  have h0 : f 0 = x := if_pos rfl
  refine ⟨f,h0,he,?_⟩
  rintro z (rfl|⟨n,rfl⟩)
  · apply tendsto_def.mpr
    intro V hV
    rw [h0] at hV
    obtain ⟨k,hk⟩ := eventually_atTop.1 (hu.eventually (eventually_mem_set.mpr hV))
    have ht : ∀ᶠ z in 𝓝[Insert.insert 0 (Set.range mark)] (0:ℝ), f z ∈ V := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mark_pos k))] with z hz h
      rcases hz with rfl|⟨i,rfl⟩
      · exact h0.symm ▸ mem_of_mem_nhds hV
      rw [he]
      apply hk
      have hh := (inv_lt_inv₀ (mark_pos k) (mark_pos i)).mpr h
      rw [mark_inv,mark_inv] at hh
      exact_mod_cast (lt_of_add_lt_add_right hh).le
    exact ht
  · have hc : ContinuousAt (fun z : ℝ => z⁻¹) (mark n) :=
      continuousAt_id.inv₀ (mark_pos n).ne'
    have hh : ∀ᶠ z in 𝓝 (mark n), (n:ℝ) < z⁻¹ ∧ z⁻¹ < (n:ℝ)+2 := by
      exact hc.eventually (Ioo_mem_nhds (by dsimp only; rw [mark_inv]; linarith)
        (by dsimp only; rw [mark_inv]; linarith))
    apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh] with z hz hz'
    rcases hz with rfl|⟨i,rfl⟩
    · simp only [inv_zero] at hz'
      exact (not_lt.mpr (Nat.cast_nonneg n) hz'.1).elim
    rw [mark_inv] at hz'
    have hi : n < i + 1 := by exact_mod_cast hz'.1
    have hj : i < n + 1 := by
      have ht : (i:ℝ) < (n:ℝ)+1 := by linarith only [hz'.2]
      exact_mod_cast ht
    rw [show i = n by omega]

theorem real_curve_test {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {D : Set X} {I : Set ℝ} {F : X × ℝ → ℝ}
    (h : ∀ (T : Set ℝ) (f : ℝ → X), ContinuousOn f T → MapsTo f T D →
      ContinuousOn (fun p : ℝ × ℝ => F (f p.1,p.2)) (T ×ˢ I)) :
    ContinuousOn F (D ×ˢ I) := by
  intro x hx
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  obtain ⟨hl,hd⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨f,hf,he,hc⟩ := real_trace (u := fun n => (u n).1) (x := x.1) (continuous_fst.continuousAt.tendsto.comp hl)
  let T := Insert.insert 0 (Set.range mark) ∩ f ⁻¹' D
  have h0 : (0,x.2) ∈ T ×ˢ I := ⟨⟨Set.mem_insert _ _,by simpa only [mem_preimage,hf] using hx.1⟩,hx.2⟩
  have ht : Tendsto (fun n => (mark n,(u n).2)) atTop (𝓝[T ×ˢ I] (0,x.2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨mark_zero.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hl),?_⟩
    filter_upwards [hd] with n hn
    exact ⟨⟨Set.mem_insert_of_mem _ (mem_range_self _),by rw [mem_preimage,he]; exact hn.1⟩,hn.2⟩
  have hp := ((h T f (hc.mono inter_subset_left) (fun _ hz => hz.2)) _ h0).tendsto.comp ht
  simpa only [Function.comp_def,he,hf,Prod.mk.eta] using hp

end Critical.Shield.Method.Vary

