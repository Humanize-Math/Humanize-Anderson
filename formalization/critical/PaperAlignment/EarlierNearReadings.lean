import PaperAlignment.EarlierNearSumSides
import PaperAlignment.EarlierNearRecover
import PaperAlignment.CrudeMeasured

/-! Point estimates and genuine local approximations at the same time and on the same safe set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}




def MotionReadings (i k : ℕ) (X : TangentV) (H κ γ K₀ : ℝ) :=
  ∀ u : PT,
    Bound ((ν₀).restrict ((h₀).safe (obs))) 128 (d.annularEntry e i k X u)
      (Real.exp (-κ*(dist u.1 u.2/obsR)) *
        (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 1) + Real.exp (-K₀*A)*H) ∧
    ∀ m₀ R : ℝ, 4 ≤ m₀ → 4*(φ.radius+m.d.φ.radius) ≤ m₀ → m₀*obsR ≤ R →
      (∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) →
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R u.1)).space] Y ∧
        Bound ((ν₀).restrict ((h₀).safe (obs))) 128
          (fun z => d.annularEntry e i k X u z - Y z)
          (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*
            (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 2) + 6*(Real.exp (-K₀*A)*H)))

theorem earlier_motion_readings (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hE : MeasurableSet E)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (ha : d.MotionGradient e ((h₀).safe (obs) ∩ Eᶜ) κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MotionTwin e ((h₀).safe (obs) ∩ Eᶜ) γ K₀)
    (hb : ∀ (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
      ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H) (hK : 6*(K₀+2) ≤ historyExponent m)
    (hs : (r₀) ≤ obsR) (hi : i ≤ k) (hk' : k ≤ endIndex)
    (hr : ∀ j ∈ Finset.Ico i k, rad j ≤ obsR)
    (hZ : ∀ u : PT, Capped ν₀ 256 (d.annularEntry e i k X u)
      (2*(Real.exp ((historyExponent m+56)*A)*H))) :
    d.MotionReadings e i k X H κ γ K₀ := by
  intro u
  have hS := (h₀).safe_meas e.bound
  have hz : AEStronglyMeasurable (d.annularEntry e i k X u) ((ν₀).restrict ((h₀).safe (obs))) :=
    ((d.rowEntry_measured hk' X e.bound e.arc u).sub
      (d.rowEntry_measured (hi.trans hk') X e.bound e.arc u)).congr
        (ae_restrict_of_ae (d.annularEntry_eq e hi hk' X u).symm)
  constructor
  · have hc := d.earlier_motion_bounds e hu hk hg hγ hγ' hN hw he h ht hl
      (hS.inter hE.compl) ha ha' hb
    exact ((d.earlier_interval e hk' hK hE hp hc hX hr hZ u).1).bound hz
  intro m₀ R hm hδ hr' hn
  refine earlier_near_recover (hm:=(OffBall.rawInfo W (testing R u.1)).le)
    (by linarith only [s.large] : 1 ≤ A) ((norm_nonneg _).trans hX) hK hE hS hp (hZ u) hz ?_
  exact d.earlier_motion_sides_interval e hu hk hg hγ hγ' hN hw he h ht hl ha ha'
    (fun {_} hj {_} h => hb X hX hj h) hs hk' u hm hδ hr' hn

end Board
end Gauge
end Critical.Shield.Method.Vary