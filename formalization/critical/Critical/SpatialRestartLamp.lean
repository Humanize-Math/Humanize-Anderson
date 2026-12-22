import Critical.SpatialRestartRelay
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartLampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
set_option Elab.async false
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

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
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




local instance spatialRestartLampSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartLampBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartLampVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing

open Shot

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem ratio {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (g : Regime C N θ) (hi' : i < k) {p : ℕ} (hm : k ≤ i+p) (hf : 4*p ≤ f) :
    rad k^2 ≤ A^f * s.grid.t (b.cut+1) := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hs := (div_le_iff₀ (d.site (hi.trans hk)).positive).mp (d.slot_compare g hk hi hi' hm).2
  rw [d.site_time] at hs
  exact hs.trans (mul_le_mul (pow_le_pow_right₀ ha hf)
    ((le_mul_of_one_le_left (d.site (hi.trans hk)).positive.le (by norm_num : (1:ℝ) ≤ 4)).trans
      b.time) (d.site (hi.trans hk)).positive.le (pow_nonneg s.pos.le _))

private theorem lamp_cost {A r t w D : ℝ} (ha : 512 ≤ A) (hr : 0 < r)
    (ht : 0 < t) (hu : w ≤ r^2) (hb : r^2 ≤ A^f*t)
    (hd : 0 ≤ D) :
    w*((2*(256*(A^2*r)))^4*(D/t^3)) ≤ A^(3*f+12)*D := by
  have hA : 0 < A := by linarith
  calc
    _ ≤ r^2*((2*(256*(A^2*r)))^4*(D/t^3)) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (512:ℝ)^4 * A^8 * (((r^2)^3 / t^3) * D) := by ring
    _ ≤ A^4 * A^8 * (A^(3*f)*D) := by
      have hh := pow_le_pow_left₀ (sq_nonneg _) hb 3
      rw [mul_pow,← pow_mul A,Nat.mul_comm f 3] at hh
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) ha 4) (by positivity))
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < t^3)).mpr hh) hd)
        (by positivity) (by positivity)
    _ = A^(3*f+12)*D := by rw [pow_add]; ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem lamp {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (ha : 512 ≤ A) (hb : rad k^2 ≤ A^f * s.grid.t (b.cut+1))
    {g : ℕ} (hg : g < ind k) {y : UnitTorus} (hy : dist y x ≤ 8*(Rk))
    {D : ℝ} (hD : 0 ≤ D) {T : Op}
    (ht : ∀ p ∈ probeWindow x (256*(Rk)), ‖Reading.report b.face.positive T p‖ ≤ D) :
    s.grid.t (g+1)*Real.sqrt (localEnergy (warm_pos (s.grid.pos (b.cut+1))) T y
      (24*(A^2*Real.sqrt (s.grid.t (g+1))))) ≤ A^(3*f+12)*D := by
  have hr := d.fit.pos hk
  have hA := s.pos
  have h₁ := s.grid.pos (g+1)
  have he : dist y x + 4*(24*(A^2*Real.sqrt (s.grid.t (g+1)))) < 256*(Rk) := by
    have hu := mul_le_mul_of_nonneg_left (d.front_radius hk hg) (sq_nonneg A)
    linarith only [hy,hu,show 0 < Rk by positivity]
  have h₂ := restart_energy b.face.positive T (by positivity) (by positivity) hD he ht
  have h₃ : ∀ t : ℝ, ∀ ht : 0 < t, b.face.S = t →
      Real.sqrt (localEnergy (warm_pos ht) T y (24*(A^2*Real.sqrt (s.grid.t (g+1))))) ≤
        (2*(256*(Rk)))^4*(D/t^3) := by
    rintro _ _ rfl
    exact h₂
  exact (mul_le_mul_of_nonneg_left (h₃ _ (s.grid.pos _) b.face_time) h₁.le).trans (lamp_cost ha hr (s.grid.pos _)
    ((s.grid.increasing hg (d.restart_level_open hk).le).trans (d.restart_front hk).1) hb hD)

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
