import PaperAlignment.AmplitudeSolve
import PaperAlignment.DecaySystem

/-! Impose the three scalar conditions on the full trial, retaining
all the original norms and covariance and the complete propagation
cost. Only the displayed kinetic reading is projected onto the axis. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudePivotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)

namespace Shooting

def axisRows (T : Readings MatrixData) : Readings MatrixData :=
  { T with z := fun j => (LinearMap.toSpanSingleton ℝ MatrixData scalarLine).comp (axisRead.comp (T.z j)) }

theorem axis_matrix {X : Tangent.Match.Velocity MatrixData} {k : ℕ}
    (h : Amplitude.restrictEnd (T.matrix k X) = 0) : (axisRows T).matrix k X = 0 := by
  change (T.m k X,T.b k X,axisRead (T.z k X)) = 0 at h
  simp only [Prod.mk_eq_zero] at h
  change (T.m k X,T.b k X,axisRead (T.z k X) • scalarLine) = 0
  rw [h.1,h.2.1,h.2.2,zero_smul]
  rfl

theorem axis_shot (z : Pivot C N) (hs : LastAxis z.t) :
    ∃! x : Tangent.Data ℝ,
      let ρ := Amplitude.insert x
      threeRows z.t (1,x) = 0 ∧ |ρ.1| ≤ 1 ∧
      |(z.forward ρ).2.1 + z.d*(z.p.g^2)^2| ≤
        Tangent.cost C*(z.p.g^2)^2*N^(-1/200:ℝ) ∧
      ‖(z.forward ρ).2.2‖ ≤ 184*(1+C)*z.p.g^2*N^(-1/200:ℝ) ∧
      ∀ i ≤ z.p.J, (z.series ρ).D i ≤ 4*(1+C)*(z.p.g*N^(-1/50:ℝ))*
        (z.p.s 0/z.p.s i)^(1/4:ℝ) := by
  obtain ⟨x,hx,hu⟩ := Amplitude.scalar_solve hs 1
  let ρ := Amplitude.insert x
  have he := Amplitude.axis_terminal hs hx
  have hh := z.chain ρ
  obtain ⟨hv,hm,_⟩ := hh.axis_velocity he z.ready.large z.p.small z.drift
  rw [abs_norm] at hm
  have ht := hh.axis_all_coordinates he
  have hw := (z.p.budget z.ready).absorb
  have hr := Real.rpow_le_one_of_one_le_of_nonpos z.ready.large
    (by norm_num : (-1/50:ℝ) ≤ 0)
  have hc := z.p.coupling
  let p := z.p.budget z.ready
  have ha := p.positive
  have hC := p.constant
  have hg : z.p.g ≤ 1 := le_trans (le_mul_of_one_le_left hc.le p.large) p.unit
  have hb : z.p.size ≤ 1 :=
    (mul_le_of_le_one_right hc.le hr).trans hg
  have ht' := ht.trans ((mul_le_of_le_one_right
    (show 0 ≤ 184*(1+p.C)*p.A*p.g by have := p.coupling; positivity) hb).trans hw)
  unfold Tangent.expense at ht'
  have h₀ : |ρ.1| ≤ 1 := by linarith only [ht',abs_nonneg ρ.2.1,abs_nonneg ‖ρ.2.2‖]
  exact ⟨x,⟨hx,h₀,hv,hm,fun i hi => hh.axis_decay he i hi⟩,fun y hy => hu y hy.1⟩

end Shooting
end Critical.Shield.Method.Vary
