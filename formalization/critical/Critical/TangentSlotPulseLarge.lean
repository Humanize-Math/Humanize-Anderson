import Critical.TangentThermalSilentHold
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseLargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w vEntry : Input} {s : Gauge W φ m B A} {j : ℕ}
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

open scoped ComplexConjugate
local notation "ν" => (volume : Measure UnitTorus)
variable {x x' : UnitTorus}
local notation "Dᵣ" => UnitTorusDomain

variable {U : Type} [MeasurableSpace U] {ρ : Measure U} [IsProbabilityMeasure ρ]
variable {F : Type} [NormedAddCommGroup F] {vEntry : U → F}

theorem clipped_pulse {T : ℝ} {Y : U → ℝ} {E : Set U}
    (hy : Bound ρ 256 Y K) (hm : MeasurableSet E)
    (he : ρ.real E ≤ Real.exp (-256*T)) :
    Bound ρ 128 (E.indicator Y) (K * Real.exp (-T)) := by
  refine ((hy.shorten (by decide : 128 ≤ 256) (by decide) E).indicator hm).mono ?_
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
    measureReal_nonneg he (by norm_num : (0:ℝ) ≤ 1/(128:ℕ)-1/(256:ℕ))).trans_eq ?_) hy.pos
  rw [←Real.exp_mul]
  norm_num
  ring_nf

theorem pulse_moment {G : Type} [NormedAddCommGroup G]
    {R E : Set U} {Y : U → ℝ} {V : U → G} {D T S : ℝ}
    (hY : Bound ρ 128 Y B)
    (hV : Capped ρ 128 V K) (hm : MeasurableSet E)
    (he : ρ.real E ≤ Real.exp (-256*T)) (hy : ∀ᵐ z ∂ρ, 0 ≤ Y z)
    (h₁ : ∀ᵐ z ∂ρ.restrict R, z ∉ E → ‖vEntry z‖ ≤ L*Y z + D*(‖V z‖ + S*Y z))
    {Q : U → ℝ} {K' : ℝ} (hQ : Bound ρ 256 Q K')
    (h₂ : ∀ᵐ z ∂ρ.restrict R, ‖vEntry z‖ ≤ M*Q z)
    (hl : 0 ≤ L) (hd : 0 ≤ D) (hs : 0 ≤ S) (hM : 0 ≤ M) :
    Capped (ρ.restrict R) 128 vEntry (L*B + D*(K+S*B) + M*(K'*Real.exp (-T))) := by
  obtain ⟨Z,hZ,hz⟩ := hV
  have ht := clipped_pulse hQ hm he
  have hh := ((hY.scale L).add ((hZ.add (hY.scale S)
    (by decide)).scale D) (by decide)).add (ht.scale M) (by decide)
  rw [Real.norm_of_nonneg hl,Real.norm_of_nonneg hs,Real.norm_of_nonneg hd,
    Real.norm_of_nonneg hM] at hh
  refine ⟨_,hh.mono_measure Measure.restrict_le_self,?_⟩
  filter_upwards [h₁,h₂, ae_restrict_of_ae hy,ae_restrict_of_ae hz] with z hq h₂' hyz hzz
  change ‖vEntry z‖ ≤ L*Y z + D*(Z z+S*Y z) + M*(E.indicator Q z)
  by_cases hb : z ∈ E
  · rw [indicator_of_mem hb]
    have hn := (norm_nonneg _).trans hzz
    exact h₂'.trans (le_add_of_nonneg_left (by positivity))
  rw [indicator_of_not_mem hb,mul_zero,add_zero]
  exact (hq hb).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hzz le_rfl) hd))


end Board
end Gauge
end Critical.Shield.Method.Vary

