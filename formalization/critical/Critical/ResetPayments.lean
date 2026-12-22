import Critical.ResetSelection

/-! Continuity of the expected volume of each mask. Equality of
eigenbasis choices is immaterial. Only the bounded potential, kinetic
symbol and gap enter the local measurements. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact Topology
variable {A t : ℝ} {D : Set ℝ} {f : ℝ → Trajectory.Body}
  {s : Gauge W φ m B N}

theorem weight_moving (s : Gauge W φ m B N) (hf : ContinuousOn f D)
    (hl : ∀ l ∈ D, N ≤ l) (hu : ∀ l ∈ D, l ≤ (⌊N⌋₊:ℝ)+1)
    (hs : ∀ l ∈ D, Trajectory.Body.Safe β J l (f l))
    (hd : D.Countable) (hj : j < s.grid.k) :
    ContinuousOn (fun l => ∫ z,
      weight ((sheet W (s.rolling l (f l)) ⌊N⌋₊ j).m z) ∂supply P) D := by
  let c l := s.rolling l (f l)
  let p := s.path id f hf hl hs
  have he (l) (_ : l ∈ D) : ((c l).pre j).ref.D = (p.ref l).D := by
    let d := s.baseAt l (f l)
    have hh := (m.rule W s.grid (c l).a ⌊N⌋₊).principal s.grid s.rolling_good.2.1.1 d j
    exact congrArg Modes.Kinetic.D hh
  apply continuousOn_of_dominated (bound := fun _ => 1)
  · intro l _
    exact (weight_integrable (μ := supply P) (sheet W (c l) ⌊N⌋₊ j)).aestronglyMeasurable
  · intro l _
    refine .of_forall fun z => ?_
    have hr := weight_range ((sheet W (c l) ⌊N⌋₊ j).range z)
    rw [Real.norm_of_nonneg hr.1]
    exact hr.2
  · exact integrable_const _
  filter_upwards [s.rolling_phases id f continuousOn_id hf hl hu hs hd hj.le] with z hz
  have hg (l) (h : l ∈ D) := s.rolling_lower (hs l h) (hl l h) (hu l h) hj.le z _
    (s.grid.step j hj).1 (s.grid.drift j hj).2
  exact weight_cont.comp_continuousOn
    (p.amplitude W m s.grid ⌊N⌋₊ j (b := fun l => (c l).pre j) z he hz hg)

namespace SequenceAt
variable (d : SequenceAt W φ m B J A N M s x i t)

include d in
theorem paid_end (hi : i ≤ s.grid.k) : Paid W (s.rolling M x) ⌊N⌋₊ i := by
  intro j hj
  have hh := ((weight_moving s d.cont d.lower d.upper d.safe d.countable (hj.trans_le hi))
    M d.last).tendsto.comp d.tend
  rw [d.atEnd] at hh
  exact le_of_tendsto hh (.of_forall fun n => d.paid n j hj)

include d in
theorem jump_end (hi : i ≤ s.grid.k) (ht : t ∈ s.grid.arc i)
    (hg : Face (s.rolling M x) t (i+1)) :
    |heightAt (s.rolling M x) P i t - heightAt (s.rolling M x) P (i+1) t| ≤
      (s.rolling M x).i.variance := by
  have hc (j) (hj : j ≤ s.grid.k) (hu : t ∈ s.grid.arc j) :
      ContinuousOn (fun l => heightAt (s.rolling l (d.f l)) P j t) d.D := by
    have hm : MapsTo (fun l => (l,t)) d.D (d.D ×ˢ s.grid.arc j) :=
      fun _ h => ⟨h,hu⟩
    have hf : Continuous (fun l : ℝ => (l,t)) := continuous_id.prodMk continuous_const
    have hh := (s.rolling_joint id d.f continuousOn_id d.cont d.lower d.upper d.safe hj).comp
      hf.continuousOn hm
    exact hh
  have hv := variance_cont s d.cont d.lower d.safe
  have hh := ((hc i hi ht).sub (hc (i+1) hg.bound hg.inside)).abs
  have he := le_of_tendsto_of_tendsto ((hh M d.last).tendsto.comp d.tend)
    ((hv M d.last).tendsto.comp d.tend) (.of_forall fun n => d.jump n hg)
  rwa [d.atEnd] at he

end SequenceAt
end Critical.Shield.Reset
