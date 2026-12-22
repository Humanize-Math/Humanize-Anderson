import PaperAlignment.VaryEndpointRoutePenultimate
import PaperAlignment.VaryEndpointRouteApex

/-! One passing arm of a two-mass comparison, through all scales simultaneously. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteArmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}


variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}
  {t : Batch.Transit} {rates : Contact.Rates} {e : TailRange}


theorem duo_arm [StandardBorelSpace Ω] [Nonempty Ω]
    (hT : TalentiSharpSobolev4)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (o : DuoData φ W u d s m B b J A r t rates e)
    (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hσ : v.massRate = t.σ) (hα : 0 < v.rate) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, let f := x n
      ∀ {k} {p : Walk W m B f b k} (h : p.Control J A (|u|+1) r),
      (p.plan A).Safe (c n) →
      ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ+1) rates
        (record f.i.length_pos (f.body (c n))) ∧
      ∀ l, j ≤ l → k ≤ l →
        (l+1 < f.i.last → PairedRead v φ W d m B b.B l
          (p.routeStamp v d (c n) l) (p.routeStamp v d (c n) (l+1))) ∧
        (l+1 = f.i.last → PairedRead v φ W d m B b.B l
          (p.routeStamp v d (c n) l) (h.topStamp v d (c n))) := by
  obtain ⟨w,ε,hb,hε,ha,htest⟩ := duo_detector hT hν hpos o
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (Walk.duo_interior o hL hM hσ hα hb hε ha)
  filter_upwards [Walk.duo_suffix o hL hM hσ hw,eventually_ge_atTop j₀] with j hs hj
  filter_upwards [hs,duo_active (b:=b) hw hε ha htest,htest,hw.width b]
    with n hs hact htest hm
  intro f k p h hz
  have hc := hact hz.1
  refine ⟨hc,?_⟩
  intro l hl hk
  exact ⟨fun hlt => h₀ l (hj.trans hl) h hk hlt hz (hm _ hz.1) htest,hs h hz hc l hl hk⟩

end Critical.Shield.Method.Vary.MatrixStart
