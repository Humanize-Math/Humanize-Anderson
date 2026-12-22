import PaperAlignment.CommonPrescribedSpeed
import Critical.MeterChord
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Classical tangent of the nonlinear change of coordinates from
variance to standard deviation. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedTangentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Input" => ℝ × State × State
open Method

def direction (x v : State) : Input :=
  (-1,(v.1,v.2.1 / (2*x.2.1),v.2.2),0)

namespace Interior
variable (h : Interior a L x) (v : State)
include h

theorem derivative : HasDerivAt (ray L x v) (direction x v) 0 := by
  have hc : HasDerivAt (fun t : ℝ => x.1+t*v.1) v.1 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add x.1
  have hg : HasDerivAt (fun t : ℝ => x.2.1^2+t*v.2.1) v.2.1 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v.2.1).const_add (x.2.1^2)
  have ht := hg.sqrt (by simp [h.coupling.ne'])
  simp only [zero_mul,add_zero,Real.sqrt_sq h.coupling.le] at ht
  have he : HasDerivAt (fun t : ℝ => x.2.2+t • v.2.2) v.2.2 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v.2.2).const_add x.2.2
  exact ((hasDerivAt_id' (0:ℝ)).const_add L).neg.prodMk
    ((hc.prodMk (ht.prodMk he)).prodMk (hasDerivAt_const (0:ℝ) (0:State)))

theorem chord {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[≠] (0:ℝ))) :
    Chord u (fun k => ray L x v (u k)) (fun _ => input L x) (input L x) (direction x v) := by
  refine ⟨hu.eventually self_mem_nhdsWithin,
    (h.limit_ray v).comp (hu.mono_right nhdsWithin_le_nhds),tendsto_const_nhds,?_⟩
  have he : ray L x v 0 = input L x := by rw [ray,add_zero,along_zero h.coupling]
  simpa only [Function.comp_def,slope_def_module,sub_zero,he] using
    (hasDerivAt_iff_tendsto_slope.mp (h.derivative v)).comp hu

#print axioms chord
end Interior
end Critical.Shield.Prescribed
