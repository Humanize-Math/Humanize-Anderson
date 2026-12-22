import Critical.TransitLevelFibre
import Critical.AlarmBridgeLevel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelSyncInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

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



variable {D' ζ V E : ℝ}

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

theorem synchronize (g₀ : Gauge W φ m.half B (scale (j+1)))
    (hr : 0 < R)
    (hs : Trajectory.Body.Safe (β/2) J (scale (j+1)) (massFibre (j+1) w c))
    (hw : LiftPoint W φ m B R j (w.point (j+1) 2 (by norm_num)) c)
    (hy : 0 < (⌊(y.point (j+1) 2 (by norm_num)).i.length⌋₊:ℝ)) :
    ∃ g : Gauge W φ m.half B (scale (j+1)),
      BelowLevel (g.sample (massFibre (j+1) w c)) P ((3/2)*R) ∧
        ∀ t, |t| ≤ 2*Real.exp (2*scale (j+1)) →
          BelowLevel (g.sample (massFibre (j+1) y t)) P ((3/2)*R) →
          LiftPoint W φ m B R j (y.point (j+1) 2 (by norm_num)) t := by
  let a := w.point (j+1) 2 (by norm_num)
  let b := y.point (j+1) 2 (by norm_num)
  have he : scale (j+1) = 2*scale j := by rw [scale_succ,mul_comm]
  obtain ⟨hc,hn,r₀,h₀⟩ := hw
  let g := g₀.repeatGauge he (w:=a) r₀
  refine ⟨g,?_,?_⟩
  · have hm := g.fibre_mate (z:=w) he.le hc (hn:=hn) (r:=r₀)
    exact (g.fibre_screen (z:=w) he hc (hn:=hn) (r₀:=r₀) rfl rfl).mp
      (below_level h₀ (by linarith only [hr]) (hm.visible_at (g.valid hs)))
  intro t ht hb
  let r₁ : Mesh q.setup (scale j) (micro (2+1) B b.i) := { r₀ with
    start := by rw [r₀.start,micro,micro,a.size.length,b.size.length] }
  refine ⟨ht,hy,r₁,?_⟩
  exact ((g.fibre_screen (z:=y) he ht (hn:=hy) (r₀:=r₁) rfl rfl).mpr hb).small

end Gauge
end Critical.Shield.Method.Vary
