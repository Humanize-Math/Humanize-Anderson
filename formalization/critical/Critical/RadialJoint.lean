import Critical.RadialSweep

/-! Continuity of the screened mean in mass and log radius. The
dominating bound may depend on the fixed cutoff and on the mesh. -/
noncomputable section
namespace Critical.Shield.VaryMass
open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 190000

variable {Z : Type} [MeasurableSpace Z] {a : RealAxis.HeatSymbol} {δ : ℝ}
  {D I : Set ℝ} {b : ℝ → Sample Z}

theorem continuous_inverse {X : Type} [TopologicalSpace X] {s : Set X}
    {U K : X → UnitTorusOperator} (hU : ContinuousOn U s) (hK : ContinuousOn K s)
    (hi : ∀ x ∈ s, IsUnit (1 - U x * K x)) :
    ContinuousOn (fun x => effectivePotential (K x) (U x)) s := by
  intro x hx
  have hh : ContinuousWithinAt (fun y => 1 - U y * K y) s x :=
    continuousWithinAt_const.sub ((hU _ hx).mul (hK _ hx))
  obtain ⟨v,hv⟩ := hi x hx
  have hc : ContinuousAt Ring.inverse (1 - U x * K x) := hv ▸ NormedRing.inverse_continuousAt v
  exact (hc.comp_continuousWithinAt (f := fun y => 1 - U y * K y) hh).mul (hU _ hx)

theorem mean_joint (a : RealAxis.HeatSymbol) (Q : ProbabilityMeasure Z)
    {C t : ℝ} (hb : 0 ≤ C) (hu : ∀ x ∈ D, ∀ z, ‖(b x).V z‖ ≤ C)
    (ht : ∀ u ∈ I, radiusTime u ≤ t)
    (hy : ∀ x ∈ D, ∀ u ∈ I, ∃ y : Contact Z δ, y.a = a ∧ y.b = b x ∧ -y.s = u)
    (hv : ∀ z, ContinuousOn (fun x => (b x).V z) D) :
    ContinuousOn (fun p : ℝ × ℝ => arcMean a (b p.1) Q p.2) (D ×ˢ I) := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  have hc : ContinuousOn (fun p : ℝ × ℝ => ∫ z, arcEntry a (b p.1) p.2 z ∂(Q : Measure Z))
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
      have hk : Continuous (fun p : ℝ × ℝ => green a (radiusTime p.2)) :=
        (continuous_iff_continuousAt.mpr fun x => (deriv_green a x).continuousAt).comp continuous_snd
      have hi : ∀ p ∈ D ×ˢ I, IsUnit (1 - (-(b p.1).V z)*green a (radiusTime p.2)) := by
        rintro ⟨x,u⟩ ⟨hx,hu''⟩
        obtain ⟨y,ha,hy,hs⟩ := hy x hx u hu''
        have hh := (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
        rw [← y.green_eq,ha,hy,hs] at hh
        exact hh
      have hh := continuous_inverse hu' hk.continuousOn hi
      have hp := l.continuous.comp_continuousOn hh
      exact hp
  have hr : Continuous (fun x => (radiusTime x:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x =>
      (radius_deriv x).continuousAt)
  exact Complex.continuous_re.comp_continuousOn ((hr.comp continuous_snd).continuousOn.mul hc)

end Critical.Shield.VaryMass
