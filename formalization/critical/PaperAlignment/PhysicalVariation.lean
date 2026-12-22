import PaperAlignment.PhysicalField

/-! The derivative of an actual trajectory is transported back to the
direction tested on the strip. Hence the result controls total variation
on the entire interval, even if the observables are not differentiable. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Topology Lifts
open scoped ENNReal ContDiff
set_option maxHeartbeats 560000
variable {v : StripField Body} {δ : ℝ} {x : StripPoint}

theorem fromPaper_line (hx : 0 < x.2.1.2.1) (u : Body) :
    HasDerivAt (fun h : ℝ => fromPaper (x + h • direction
      (physicalSpeed (Real.sqrt x.2.1.2.1) u))) (-direction u) 0 := by
  have hp : 0 < (fromPaper x).2.1.2.1 := Real.sqrt_pos.mpr hx
  have he := physicalRay_deriv hp u
  have heq : (fun h : ℝ => fromPaper (x + h • direction
      (physicalSpeed (Real.sqrt x.2.1.2.1) u))) =
      physicalRay (fromPaper x) (physicalSpeed (fromPaper x).2.1.2.1 u) := by
    funext h
    simp [physicalRay,fromPaper,Real.sq_sqrt hx.le,direction]
  rw [heq]
  exact he

theorem StripField.pullback (hd : 0 < δ) {γ : ℝ → StripPoint} {t : ℝ}
    (hx : 2*δ ≤ (γ t).2.1.2.1) (h : HasDerivAt γ (direction (v.paper δ (γ t))) t) :
    HasDerivAt (fromPaper ∘ γ) (-direction (v.joint (fromPaper (γ t)))) t := by
  have hp : 0 < (γ t).2.1.2.1 := (mul_pos zero_lt_two hd).trans_le hx
  have hu := ((fromPaper_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have hl := fromPaper_line hp (v.joint (fromPaper (γ t)))
  rw [← StripField.paper_eq hd hx] at hl
  have ha : HasDerivAt (fun s : ℝ => γ t + s • direction (v.paper δ (γ t)))
      (direction (v.paper δ (γ t))) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const
      (direction (v.paper δ (γ t)))).const_add (γ t)
  have he := (hu.comp_hasDerivAt t h)
  have hu' : HasFDerivAt fromPaper (fderiv ℝ fromPaper (γ t))
      (γ t + (0:ℝ) • direction (v.paper δ (γ t))) := by simpa using hu
  have hline : HasDerivAt (fromPaper ∘ (fun s : ℝ => γ t + s • direction (v.paper δ (γ t))))
      ((fderiv ℝ fromPaper (γ t)) (direction (v.paper δ (γ t)))) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hu' ha
  have heq := hline.unique hl
  rw [heq] at he
  exact he

namespace Sensors
variable (s : Sensors Body) {D : Set StripPoint}

theorem physical_variation (hw : s.Works D v) (hd : 0 < δ)
    (i : s.ι) (hv : 0 ≤ s.rate i) {a b : ℝ} (γ : ℝ → StripPoint)
    (h : ∀ t ∈ Icc a b, HasDerivAt γ (direction (v.paper δ (γ t))) t)
    (hl : ∀ t ∈ Icc a b, NearLip (s.read i) (fromPaper (γ t)))
    (hγ : ∀ t ∈ Icc a b, 2*δ ≤ (γ t).2.1.2.1 ∧ fromPaper (γ t) ∈ D ∩ s.use i) :
    eVariationOn (s.read i ∘ (fromPaper ∘ γ)) (Icc a b) ≤ ENNReal.ofReal (s.rate i * (b-a)) := by
  apply Slow.total_variation _ hv
  refine slow_of_rays (fun t ht => StripField.pullback hd (hγ t ht).1 (h t ht)) hl ?_
  intro t ht
  obtain ⟨_,h₁,h₂⟩ := hγ t (Ico_subset_Icc_self ht)
  exact ((hw _ h₁).2 i h₂).backward.ray

end Sensors
end Critical.Trajectory
