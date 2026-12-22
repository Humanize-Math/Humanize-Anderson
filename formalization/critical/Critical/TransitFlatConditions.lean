import Critical.TransitFlatEntry
import Critical.TransitFlatTwo
import Critical.TransitFlatCoverage
import Critical.TransitFlatTarget
import Critical.TransitFlatTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatConditionsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def FlatTape.LocalBounds (r : FlatTape h Γ I) (b : Bounds) (K C R L : ℝ) : Prop :=
  let X := fixedColumn r.start (w₀).2.1.2.1 (v₀)
  let H := (r.rows b).flatHeight r.plan X (1601*(L*(cost₀)))
  1 ≤ r.plan.C ∧ r.plan.C ≤ C ∧
  400*r.plan.C*(2400*R+1024/(β/2)^2) ≤ 1601*L ∧ K ≤ r.plan.C ∧
  (∀ Y, (Y = -Critical.Budget.a * Seed.View.midway (β/2) (A₀) ∨ Y = -(β/2)*(2*(A₀))) →
    ∃ i ≤ r.plan.J, r.atTime i = Y) ∧
  r.Begins b ∧
  (∀ i < r.plan.J, 0 ≤ b.F i X) ∧
  (∀ i < r.plan.J, (r.rows b).StationaryStep r.plan X H i) ∧
  (∀ i ≤ r.plan.J, ‖(r.rows b).z i X‖ ≤ 1601*(L*(cost₀)) + r.plan.slack H) ∧
  (∀ i < r.plan.J, r.plan.R*(|(r.rows b).b i X|/r.plan.g) ≤ r.plan.slack H) ∧
  ∀ i, g.terminalCut ≤ i → i < g.grid.k → g.grid.logPoint (i+1) = (t₀) →
    RightSlope (fun s => g.jumpAt i (levelState j w y f s)) t ((r.plan.slack H/2)/2)

def SurveyAt (h : g.Room (levelInput j w y f t)) (K C R L : ℝ) : Prop :=
  ∃ (Γ I : Type) (_ : MeasurableSpace Γ) (r : FlatTape h Γ I) (b : Bounds),
    r.LocalBounds b K C R L

theorem SurveyAt.flat
    (path : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (b : g.Large X (A₀)) (hb : β/2 ≤ 1/100) (hs : radiusTime (t₀) ≤ β/2)
    (pt : g.LevelPoint w y f t) (hf : g.FreeLevel (levelState j w y f t))
    (hl : 1 ≤ L) (hn : 5000 ≤ (A₀)) (he : 1600*C ≤ Real.exp (5*(A₀)))
    {hu : β/2 ≤ 1/100000000}
    (hstart : FirstStationary W φ m.half B (J/2) (A₀) K hu)
    (htime : 1 + Real.log (8*(2+1+B+1))/2 ≤ (β/2)*(A₀)/20)
    (ha : SurveyAt h K C R L) :
    FlatSurvey h C (L*(cost₀)) (v₀) := by
  obtain ⟨Γ',I',m',r,z,hp,hc,hr,hk,hy,hi,hF,hS,hZ,hB,hJ⟩ := ha
  have hc' := hp.trans hc
  have hw : 5000 ≤ (A₀)^C := hn.trans (Real.self_le_rpow_of_one_le (by linarith only [hn]) hc')
  have hu := (naturalSize_bound (w:=w) (y:=y) r.large).1
  have hp' := zero_lt_one.trans_le hl
  have hD (x : Tangent.Match.Velocity Lifts.MatrixData) :
      0 ≤ (r.rows z).D 0 x := ENNReal.toReal_nonneg
  have hin := hi.stationary hstart (path.level t (Ioo_subset_Icc_self ht))
    (path.safe t (Ioo_subset_Icc_self ht)) hf htime hk
  refine ⟨Γ',I',m',r,z,⟨?_,hin,⟨hp,by positivity,hD _,hF,?_,hS,hZ,hB⟩⟩,hy⟩
  · linarith only [mul_le_mul_of_nonneg_left hw (zero_le_one.trans hc'),hc,hp]
  let v := fixedColumn r.start (w₀).2.1.2.1 (v₀)
  let H := (r.rows z).flatHeight r.plan v (1601*(L*(cost₀)))
  have hh : 1601*(L*(cost₀))+|v.2.1| ≤ H :=
    le_add_of_nonneg_right ((hD v).trans
      (((r.rows z).series v).le_largest (Nat.zero_le r.plan.J)))
  have h₀ : 0 ≤ H := (add_nonneg (by positivity) (abs_nonneg _)).trans hh
  have hj : 0 ≤ r.plan.slack H/2 :=
    div_nonneg (div_nonneg h₀ (mul_nonneg (by norm_num) r.plan.constant)) (by norm_num)
  exact terminal_charge path ht e d hm b hb hs pt hf r z hp hl
    (by linarith only [he,hc]) hr hh (g.jump_slope hj hJ)

end Gauge
end Critical.Shield.Method.Vary
