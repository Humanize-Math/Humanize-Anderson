import Critical.TransitFlatFee
import Critical.TransitFlatPrice
import Critical.TransitFlatScalar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatTargetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

theorem terminal_charge (path : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (b : g.Large X (A₀)) (hb : β/2 ≤ 1/100) (hs : radiusTime (t₀) ≤ β/2)
    (pt : g.LevelPoint w y f t) (hf : g.FreeLevel (levelState j w y f t))
    (r : FlatTape h Γ I) (z : Bounds)
    (hp : 1 ≤ r.plan.C) (hl : 1 ≤ L)
    (hc : 1600*r.plan.C ≤ Real.exp (5*(A₀)))
    (hr : 400*r.plan.C*(2400*R+1024/(β/2)^2) ≤ 1601*L)
    (hh : 1601*(L*(cost₀))+|-(v₀).1*r.start^2| ≤ H)
    (hj : RightSlope (fun s => g.lastJump (levelState j w y f s)) t (r.plan.slack H/2)) :
    |(r.rows z).m r.plan.J (fixedColumn r.start (w₀).2.1.2.1 (v₀))| ≤ r.plan.slack H := by
  have ha := scale_pos (j+1)
  have hu := (naturalSize_bound (w:=w) (y:=y) r.large).1
  have hv := stationary_gain e d (by linarith only [hb]) hm ht f
  have hn := stationary_norm ha.le r.length hl hu hv hh
  have hk : ‖kinetic (v₀)‖ ≤ (cost₀) :=
    le_add_of_nonneg_right (div_nonneg (abs_nonneg _) ha.le)
  have hm' : 1601*(L*(cost₀)) ≤ H := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  have hc' := terminal_reserve r.plan hp hr hc hu hl hm'
  have he := coupling_fee path ht e d hm
  let p := r.shot r.plan.J
  have hf' : RightSlope (fun s => p.scalarAt (levelInput j w y f s)) t
      (2400*R*(cost₀)+r.plan.slack H/2) := by
    have hh' {Y : ℝ} (hy : Y = (t₀)) (p' : g.Shot Y) :
        RightSlope (fun s => p'.scalarAt (levelInput j w y f s)) t
          (2400*R*(cost₀)+r.plan.slack H/2) := by
      subst Y
      exact pt.first ht hf p' he hj
    exact hh' r.last p
  have ht' := p.final_row (f:=levelInput j w y f) (t:=t) (e:=(v₀)) b hb r.last ((congrArg radiusTime r.last).le.trans hs)
    ((Real.exp_pos _).trans_le r.length) r.around pt.velocity h (hf.rare p r.last.le h) hf'
  refine ht'.trans ((add_le_add (add_le_add le_rfl ?_) ?_).trans hc')
  · exact mul_le_mul_of_nonneg_left hk (by positivity)
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end Gauge
end Critical.Shield.Method.Vary
