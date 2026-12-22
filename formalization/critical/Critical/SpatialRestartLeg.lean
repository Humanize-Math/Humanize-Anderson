import Critical.SpatialRestartWeighted
import Critical.TangentSlotPulseLegs
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartLegFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartLegSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartLegBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartLegVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem leg_center {r κ : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {x p : UnitTorus} (hp : dist p x ≤ r) (f : UV) :
    ‖Decay.weight (-taperLeg x r κ) f‖ ≤
      Real.exp κ*‖Decay.weight (screeningDistanceWeight p r κ) f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weight_eval (-taperLeg x r κ) f,
    weight_eval (screeningDistanceWeight p r κ) f] with y hy hh
  rw [hy,hh,←mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (taperLeg_center x hr hu hk hp y)) (norm_nonneg _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem leg_pair {t r κ L : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {x p q : UnitTorus} (hp : dist p x ≤ r) (hq : dist q x ≤ r)
    {f g : UV} (hf : LocalLeg ht f p r κ L) (hg : LocalLeg ht g q r κ L)
    (T : Op) :
    ‖⟪f,T g⟫_ℂ‖ ≤ (Real.exp κ*L)^2 * Real.sqrt (Shot.Thermal.energy ht T (taperLeg x r κ) (taperLeg x r κ)) := by
  obtain ⟨u,hf,rfl⟩ := hf
  obtain ⟨v,hg,rfl⟩ := hg
  let a := taperLeg x r κ
  let b := Decay.weight (-a)
  have he (f : UV) : Decay.weight a (b f) = f := by
    simpa only [neg_neg] using weight_cancel (-a) f
  have hh := weighted_pair ht T a a (b u) (b v)
  dsimp only at hh
  rw [he,he] at hh
  have h₁ := (leg_center hr hu hk hp u).trans
    (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  have h₂ := (leg_center hr hu hk hq v).trans
    (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)
  refine hh.trans ((mul_le_mul h₁
    (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _)) (by positivity)
    ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold a
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem report_tapered {t : ℝ} (ht : 0 < t) (T : Op) (x : UnitTorus)
    (r κ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    tapered (pairVol) (probeFee x r κ) (fun u => ‖Reading.report ht T u‖ / σ) =
      (t^3/σ) * Real.sqrt (Shot.Thermal.energy (Shot.warm_pos ht) T (taperLeg x r κ) (taperLeg x r κ)) := by
  have he (p : PT) :
      ‖‖Reading.report ht T p‖/σ‖ = t^3/σ * ‖physicalHeatSmoothedKernel (Shot.warm_pos ht) T p‖ := by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hσ.le)]
    unfold Reading.report
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ht.le 3),div_mul_eq_mul_div]
  unfold tapered
  simp_rw [he,mul_pow, mul_left_comm (probeFee x r κ _) ((t^3/σ)^2)]
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
