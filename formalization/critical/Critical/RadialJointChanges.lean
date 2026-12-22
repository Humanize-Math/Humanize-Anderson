import Critical.RadialMatrix

/-! Continuity of the screened mean in mass, intensity, matrix and
log radius, integrated on the original probability space. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} {D I : Set ℝ} {b : ℝ → Sample Z}

theorem mean_joint (a : Path D) (Q : ProbabilityMeasure Z)
    {C t : ℝ} (hb : 0 ≤ C) (hu : ∀ x ∈ D, ∀ z, ‖(b x).V z‖ ≤ C)
    (ht : ∀ u ∈ I, radiusTime u ≤ t)
    (hy : ∀ x ∈ D, ∀ u ∈ I, ∃ y : Contact Z δ, y.a = a.symbol x ∧ y.b = b x ∧ -y.s = u)
    (hv : ∀ z, ContinuousOn (fun x => (b x).V z) D) :
    ContinuousOn (fun p : ℝ × ℝ => arcMean (a.symbol p.1) (b p.1) Q p.2) (D ×ˢ I) := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  have hc : ContinuousOn (fun p : ℝ × ℝ => ∫ z, arcEntry (a.symbol p.1) (b p.1) p.2 z ∂(Q : Measure Z))
      (D ×ˢ I) := by
    apply continuousOn_of_dominated (bound := fun _ => ‖e‖*((C+C*(t/δ)*C)*‖e‖))
    · rintro ⟨x,u⟩ ⟨hx,hu'⟩
      obtain ⟨y,ha,hy,hs⟩ := hy x hx u hu'
      simpa only [ha,hy,hs] using y.arc_meas.aestronglyMeasurable (μ := (Q : Measure Z))
    · rintro ⟨x,u⟩ ⟨hx,hu'⟩
      obtain ⟨y,ha,hy,hs⟩ := hy x hx u hu'
      have hS : y.S ≤ t := by
        change radiusTime (-y.s) ≤ t
        rw [hs]
        exact ht _ hu'
      refine .of_forall fun z => ?_
      have hh := y.arc_bound hb hS z (by rw [hy]; exact hu _ hx z)
      rw [ha,hy,hs] at hh
      exact hh
    · exact integrable_const _
    · refine .of_forall fun z => ?_
      let l := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 e)
      have hu' : ContinuousOn (fun p : ℝ × ℝ => -(b p.1).V z) (D ×ˢ I) :=
        ((hv z).comp continuous_fst.continuousOn (fun _ h => h.1)).neg
      have hi : ∀ p ∈ D ×ˢ I, IsUnit (1 - (-(b p.1).V z)*green (a.symbol p.1) (radiusTime p.2)) := by
        rintro ⟨x,u⟩ ⟨hx,hu''⟩
        obtain ⟨y,ha,hy,hs⟩ := hy x hx u hu''
        have hh := (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
        rw [← y.green_eq,ha,hy,hs] at hh
        exact hh
      have hh := VaryMass.continuous_inverse hu' a.inverse hi
      have hp := l.continuous.comp_continuousOn hh
      exact hp
  have hr : Continuous (fun x => (radiusTime x:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x =>
      (radius_deriv x).continuousAt)
  exact Complex.continuous_re.comp_continuousOn ((hr.comp continuous_snd).continuousOn.mul hc)


end Critical.Shield.VaryMatrix
