import Critical.TransitFlatDelta
import Critical.StripRayFromPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatNearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)


variable {v : Input} {k : Grid 4} {X : ℝ}

theorem scalar_lipschitz (hw : ∀ᶠ u in 𝓝 w, g.Room u) :
    NearLip p.scalarAt w := by
  obtain ⟨K,hK,hs⟩ := p.mode_second
  obtain ⟨M,_,hu⟩ := p.uniform_mode
  have ht := Mass.pos y
  refine ⟨radiusTime y*Real.sqrt K+1,by positivity,{x | g.Room x},hw,?_⟩
  intro x hx z hz
  let F := p.observedMode 0
  have hf (u : Input) : MemLp (F u) 2 ν₀ := MemLp.of_bound
    (p.mode_meas _ _).aestronglyMeasurable M (.of_forall fun a => by
      rw [Real.norm_eq_abs]
      exact hu 0 u a)
  have hd := (hf x).sub (hf z)
  have he' : (∫ a, F x a - F z a ∂ν₀)^2 ≤ K * dist x z^2 := by
    have hh := variance_nonneg (F x - F z) ν₀
    rw [variance_def' hd] at hh
    exact (sub_nonneg.mp hh).trans (hs (show g.Room x from hx) (show g.Room z from hz) 0).2
  rw [Real.dist_eq,scalarAt,scalarAt,← mul_sub,abs_mul,abs_of_pos ht,
    ← integral_sub (p.mode_finite _ _) (p.mode_finite _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hK]
  exact he'

theorem EarlySlope.from_curve (p : g.Shot (-N/100)) {f : ℝ → Input} {T : ℝ}
    (hw : ∀ᶠ u in 𝓝 (f t), g.Room u) (hf : HasDerivAt f v t)
    (hs : Trajectory.RightSlope (fun u => p.scalarAt (f u)) t T) :
    p.EarlySlope (f t) v T :=
  hs.linearize (p.scalar_lipschitz hw) hf

end Shot
end Gauge
end Critical.Shield.Method.Vary
