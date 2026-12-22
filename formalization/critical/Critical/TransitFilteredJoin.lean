import Critical.TransitSparseProjection

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredJoinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse.Pulse
open Tangent.Even
open scoped ENNReal
local notation "μ" => (volume : Measure UnitTorus)

variable {S : Set Ω} {n : ℕ} (p d : Pulse P S n (B/4))
local notation "ν" => (Measure.restrict (P : Measure Ω) S)

theorem slice_bound {L : ℝ} (f : Pulse P S n L) (x u : UnitTorus) :
    Bound ν (2*n) (fun z => f.X (z,x) u) L :=
  ⟨f.pos, (f.joint.comp ((measurable_id.prodMk measurable_const).prodMk
    measurable_const)).aestronglyMeasurable, f.moment x u⟩

def expand : Pulse P S n B where
  pos := by linarith only [p.pos]
  order := p.order
  κ := p.κ
  kernel := p.kernel
  finite := p.finite
  nonneg := p.nonneg
  mass := p.mass
  X := p.X
  joint := p.joint
  sign := p.sign
  bounded := p.bounded
  moment x u := (p.moment x u).trans (ENNReal.ofReal_le_ofReal (by linarith only [p.pos]))

def join : Pulse P S n B where
  pos := by linarith only [p.pos]
  order := p.order
  κ x := (p.κ x + d.κ x)/2
  kernel := (p.kernel.add d.kernel).div_const _
  finite := (p.finite.add d.finite).div_const _
  nonneg x := by have := p.nonneg x; have := d.nonneg x; positivity
  mass := by
    rw [integral_div,integral_add p.finite d.finite]
    linarith only [p.mass,d.mass]
  X z u := 2*(p.X z u + d.X z u)
  joint := measurable_const.mul (p.joint.add d.joint)
  sign z x u := by have := p.sign z x u; have := d.sign z x u; positivity
  bounded z := by
    obtain ⟨a,ha⟩ := p.bounded z
    obtain ⟨b,hb⟩ := d.bounded z
    exact ⟨2*(a+b),fun x u => mul_le_mul_of_nonneg_left (add_le_add (ha x u) (hb x u))
      (by norm_num)⟩
  moment x u := by
    have hu := ((p.slice_bound x u).add (d.slice_bound x u)
      (mul_pos (by decide : 0 < 2) p.order).ne').scale 2
    exact (hu.mono (show ‖(2:ℝ)‖ * (B/4+B/4) ≤ B by
      norm_num; linarith)).upper

theorem join_dominates {E : Set UnitTorus} {c : ℝ} {z : Ω}
    {U V : UnitTorus → UnitTorusL2} (hc : 0 ≤ c)
    (hu : p.dominates E c z U) (hv : d.dominates E c z V) :
    (p.join d).dominates E c z (fun x => U x - V x) := by
  filter_upwards [hu,hv] with x hx hx'
  filter_upwards [hx,hx',ae_restrict_of_ae (Lp.coeFn_sub (U x) (V x))] with u ha hb he
  rw [he,Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans ?_)
  change _ ≤ c * ((p.κ x + d.κ x)/2) * (2*(p.X (z,x) u + d.X (z,x) u))
  linarith only [mul_nonneg (mul_nonneg hc (p.nonneg x)) (d.sign z x u),
    mul_nonneg (mul_nonneg hc (d.nonneg x)) (p.sign z x u)]

end Sparse.Pulse


end Gauge.Shot
end Critical.Shield.Method.Vary
