import Critical.TransitEndMatch
import Critical.TransitChord

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}


variable {q φ W d B s m} {k j : ℕ}


/-- The unbounded displacement argument uses the very same mass derivative
as local continuation. Only the entrance step uses the physical length. -/
theorem EndSegments.chord {i : Cutoff} {x : ℝ} (h : q.EndSegments φ W d B s m J A j)
    (hj : 1 ≤ scale j) (hη : 0 < q.η) (hv : j < i.last)
    (hi : Record.Corridor i.length i) (hs : |i.y/i.length-1| ≤ 1/Real.sqrt i.length)
    (hb : |(q.plan i).base| ≤ q.L*Real.exp (2*i.length))
    (hc : q.ShortClock (q.point (j+1) (q.record i x (j+1))))
    (he : j+1 = i.last → |x| ≤ q.L*Real.exp (2*i.length) ∧
      q.LastSegment φ W d B s m J A i x)
    (ch : q.Chord φ W d B s m J A i x j) :
    q.ReturnLines φ W d B s m i x j 7 := by
  obtain ⟨hf,hr,ht⟩ := ch
  obtain ⟨ha',he',hh⟩ := h.pair hj hη _ _ hc hf
  refine ⟨⟨ha',hr he'⟩,hh,?_⟩
  intro hl
  obtain ⟨hx,hlast⟩ := he hl
  have hd := dyadic_of_lt hv
  rw [← hl] at hd
  have hh' := hlast hi hx
  rw [← hl] at hh'
  have hu := h (j+1) (Nat.le_succ j) _ hd.1 hd.2.le _ hb (q.short_terminal hi hx hs) hh'
  exact ⟨broaden hu (mul_pos s.beta (scale_pos _)) i.length_pos (scale_pos j),ht hl hi hx⟩

end Critical.Trajectory.Chart
