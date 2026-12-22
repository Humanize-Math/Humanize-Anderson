import Critical.SpatialRestartBall
import Critical.SpatialRestartApply
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartTiltFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartTiltSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartTiltBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartTiltVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem relay_return (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :
    Shot.returned a b z (Shot.normalPulse a x) = ((a.base⁻¹:ℝ):ℂ) •
      Shot.returned a b z (Reading.pulse a x) := by
  unfold Shot.returned Shot.normalPulse Reading.pulse
  rw [map_smul,map_smul,smul_sub]


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem relay_pair (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω)
    (hp : a.b.ref.D = b.b.ref.D) (v : State) (V U P T : Op) (p : PT)
    (hP : P = Shot.sandwich a z v V) (hT : T = Shot.sandwich b z v U) :
    let F (x : UnitTorus) := Shot.returned a b z (Shot.normalPulse a x)
    ‖Reading.report a.positive P p‖ ≤
      a.S^3*b.base^2*‖⟪F p.1,T (F p.2)⟫_ℂ‖ +
      ‖Reading.jump a z (V-U) p‖ := by
  intro F
  let F' (x : UnitTorus) := Shot.returned a b z (Reading.pulse a x)
  have he : Reading.report a.positive P p =
      ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
        ⟪F' p.1,T (F' p.2)⟫_ℂ) - Reading.jump a z (V-U) p := by
    unfold F'
    rw [hP,hT,Reading.report_pulse,Reading.jump,←mul_sub,
      ← Shot.restart a b z hp v V U,←mul_assoc,
      ←Complex.ofReal_mul,div_mul_cancel₀ _ (sq_pos_of_pos a.base_pos).ne']
  rw [he]
  refine (norm_sub_le _ _).trans_eq (congrArg (· + ‖Reading.jump a z (V-U) p‖) ?_)
  unfold F F'
  have ha := a.positive
  have hb := a.base_pos
  rw [relay_return,relay_return,map_smul,inner_smul_left,inner_smul_right,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_mul,norm_mul,
    Complex.conj_ofReal,Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ a.S^3 / a.base^2 by exact div_nonneg (pow_nonneg ha.le _) (sq_nonneg _)),
    Real.norm_of_nonneg (show 0 ≤ a.base⁻¹ from inv_nonneg.mpr hb.le)]
  rw [div_eq_mul_inv,←inv_pow]
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary
