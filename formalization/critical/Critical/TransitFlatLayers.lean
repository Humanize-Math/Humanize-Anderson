import Critical.TransitFlatCentered
import Critical.TransitFlatRange
import Critical.TransitFlatBill
import Critical.TransitFlatConditions

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatLayersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {C : ℝ}

def FlatTape.LayerTests (r : FlatTape h Γ I) (L : ℝ) : Prop :=
  let X := fixedColumn r.start (w₀).2.1.2.1 (v₀)
  let b := r.bill
  let H := (r.rows b).flatHeight r.plan X (1601*(L*(cost₀)))
  (∀ i < r.plan.J, r.MeanStep i X H ∧ r.LocalMoment i X H) ∧
  (∀ i ≤ r.plan.J, ‖(r.rows b).z i X‖ ≤ 1601*(L*(cost₀)) + r.plan.slack H) ∧
  (∀ i < r.plan.J, r.plan.R*(|(r.rows b).b i X|/r.plan.g) ≤ r.plan.slack H) ∧
  ∀ i, g.terminalCut ≤ i → ∀ (hi : i < g.grid.k) (he : g.grid.logPoint (i+1) = (t₀)),
    ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝[>] t,
      h.EdgeDelta hi he (levelState j w y f s) ((s-t)*(((r.plan.slack H/2)/2)+ε))

theorem FlatTape.LayerTests.survey {r : FlatTape h Γ I} (d : r.LayerTests L)
    (path : g.LevelPath J R T w y a u f) (ht : t ∈ Ioo (0:ℝ) 1) (pt : g.LevelPoint w y f t)
    (hf : g.FreeLevel (levelState j w y f t))
    (hr : EdgeRange W φ m.half B J R (A₀))
    (hK : 1 ≤ K) (hk : K ≤ r.plan.C) (hc : r.plan.C ≤ C)
    (hl : 1 ≤ L) (hp : 400*r.plan.C*(2400*R+1024/(β/2)^2) ≤ 1601*L)
    (hconst : Tangent.Reading.charge ≤ r.plan.C)
    (hsmall : Tangent.Reading.charge*r.plan.g ≤ r.plan.ζ/2)
    (hscale : ∀ i < r.plan.J, r.plan.d i =
      ((Real.exp (r.atTime (i+1))/Real.exp (r.atTime i))^2)⁻¹)
    (hi : r.Begins r.bill)
    (hy : ∀ Y, (Y = -Critical.Budget.a * Seed.View.midway (β/2) (A₀) ∨ Y = -(β/2)*(2*(A₀))) →
      ∃ i ≤ r.plan.J, r.atTime i = Y) :
    SurveyAt h K C R L := by
  obtain ⟨hS,hZ,hB,hJ⟩ := d
  let v := fixedColumn r.start (w₀).2.1.2.1 (v₀)
  let H := (r.rows r.bill).flatHeight r.plan v (1601*(L*(cost₀)))
  have hu := (naturalSize_bound (w:=w) (y:=y) r.large).1
  have hd : 0 ≤ (r.rows r.bill).D 0 v := ENNReal.toReal_nonneg
  have h₀ : 0 ≤ H :=
    add_nonneg (add_nonneg (by positivity) (abs_nonneg _))
      (hd.trans (((r.rows r.bill).series v).le_largest (Nat.zero_le r.plan.J)))
  have hSteps : ∀ i < r.plan.J, (r.rows r.bill).StationaryStep r.plan v H i := by
    intro i hi
    obtain ⟨hm,hpoint⟩ := hS i hi
    obtain ⟨hh,hf'⟩ := hm.transport hi (hK.trans hk) (hscale i hi)
    exact ⟨hh,hf',hpoint.step hm hi hconst hsmall h₀ (hscale i hi)⟩
  refine ⟨Γ,I,_,r,r.bill,hK.trans hk,hc,hp,hk,hy,hi,fun i _ => r.F_nonnegative i _,hSteps,hZ,hB,?_⟩
  intro i hi' hj he
  have hv : 0 ≤ (r.plan.slack H/2)/2 :=
    div_nonneg (div_nonneg (div_nonneg h₀ (mul_nonneg (by norm_num) r.plan.constant))
      (by norm_num)) (by norm_num)
  obtain ⟨R₀,hR,hM⟩ := hr.reset
  exact path.jump_from_differences ht pt hf h hj he hv hr.large hr.time hr.energy hr.cost
    hR hM hr.fourth (hJ i hi' hj he)

end Gauge
end Critical.Shield.Method.Vary
