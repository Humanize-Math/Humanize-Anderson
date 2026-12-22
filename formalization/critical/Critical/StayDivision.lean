import Critical.StayHigh
import Critical.StaySchur
import Critical.StaySup

/-! Division at the kernel level suffices at every low input mode.
The same deterministic row estimate applies to both Green images. -/
noncomputable section
namespace Critical.Stay.Source.Kernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {d : Modes.Sample Ω}
  {S g M K : ℝ} {k : Grid 4} {b : Source Q d S} (h : Kernel b g)
local notation "μ" => (Q : Measure Ω)
local notation "ν" => (volume : Measure UnitTorus)


structure Rows (h : Kernel b g) (K : ℝ) where
  C : ℝ
  D : ℝ
  nonneg : 0 ≤ C
  bound : ∀ x z, (∫ y, ‖h.full x (z,y)‖) ≤ C
  moments : ∀ z y, (∫ x, ‖h.u x z y‖^58 ∂μ) ≤ D
  cost : (2*C^2*g)^2*D ≤ K/4

def Rows.split {h : Kernel b g} (r : h.Rows K) (hg : 0 < g) (hs : 0 < S)
    (hh : HeatMaximum b.G b.cube) (k : Grid 4) : b.Split g K k where
  lo := h.lo
  ρ := h.ρ
  u := h.high
  M := 2*r.C^2
  nonneg := by positivity
  low := .of_forall (h.low hg)
  sup := b.p₂_sup k hs hg r.nonneg hh (Filter.Eventually.of_forall
    fun x f {_} hm hf => h.infinity x f hm (r.bound x) hf)
  kernel := .of_forall h.high_kernel
  threshold := .of_forall fun x => .of_forall fun z => .of_forall fun y => h.threshold x z y
  row := .of_forall fun x => .of_forall fun z => h.row _ x z
  rows := .of_forall (h.rows_int _)
  mass := h.mass _
  moment := (h.moment (by positivity : 0 ≤ 2*r.C^2) hg r.moments).trans r.cost

end Critical.Stay.Source.Kernel
