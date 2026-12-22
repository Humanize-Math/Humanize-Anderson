import Critical.TransitFlatChange
import Critical.AnnulusRateRMS
import Critical.TransitFlatIdentity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Room



open Outer.Residual
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

private theorem response_identity {Z : Type} [MeasurableSpace Z]
    (a : Contact Z β) (hz : a.a.ω 0 = 1) (z : Z) :
    state a z (e₀) = a.response z := by
  have he := inverse_step (H := -(a.b.V z)) (a.inverse z) a.frozen_free (fun u => by
    rw [a.screened_add z,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
  rw [mul_neg,neg_mul] at he
  have hh : a.G z (e₀) = (a.base:ℂ) • state a z (e₀) := by
    rw [sub_eq_iff_eq_add'.mp he,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,a.a.shortGreen_mode,
      hz,map_smul,← sub_eq_add_neg,Outer.Residual.state,smul_sub]
    rfl
  have hb : (a.base:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  rw [Contact.response,hh,Complex.ofReal_inv,inv_smul_smul₀ hb]

theorem edge_response (h : g.Room w) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    h.edgeVector hj hy = (h.contact hj hy).response := by
  funext z
  apply response_identity
  change matrixSymbol h.data.G 0 = 1
  simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]

theorem edge_law (h : g.Room (-A,x,0)) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    {a : Contact (Space Ω) β} (hs : Reset.Solution (g.sample x) j y a) :
    (ν₀).map (h.edgeVector hj hy) = (supply P).map a.response := by
  rw [h.edge_response]
  refine h.response_law hj hy (neg_neg A).ge ?_
  change Reset.Solution (g.rolling (- -A) x) j y a
  rwa [neg_neg,g.rolling_at_base]

end Room
end Gauge
end Critical.Shield.Method.Vary
