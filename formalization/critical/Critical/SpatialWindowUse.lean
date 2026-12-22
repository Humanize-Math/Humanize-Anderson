import Critical.SpatialWindowTransfer
import Critical.SpatialWindowCurrent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowUseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



local instance spatialWindowUseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowUseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {δ : ℝ}
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)



variable {p : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem old_plate (hk : k ≤ endIndex)
    {F : Set (ℕ → Ω)}
    (hf : (ν₀).real F ≤ Real.exp (-(5*(plateDepth c).val)*A))
    (hp : RateProbes s K)
    (hb : ∀ᵐ z ∂ν₀, z ∉ F → z ∈ (h₀).frozenSafe (level s N θ k) →
      (h₀).SensorBound (π₀) (level s N θ k) (strip (stripRate δ) A) z hp ∧
      (h₀).EnergyBound (π₀) (level s N θ k) (strip (stripRate δ) A) z) :
    (ν₀).real F ≤ Real.exp (-256*((c+11)*A)) ∧ d.UniformGradient k hp (stripRate δ) F := by
  refine ⟨hf.trans (Real.exp_le_exp.mpr ?_),?_⟩
  · have hc : 256*(c+12) ≤ (plateDepth c).val := le_max_right _ _
    have hx : 1 ≤ (plateDepth c).val := le_max_left _ _
    exact (mul_le_mul_of_nonneg_right (show -(5*(plateDepth c).val) ≤ -256*(c+11)
      by linarith only [hc,hx]) s.pos.le).trans_eq (mul_assoc _ _ _)
  have hs := (h₀).frozenSafe_meas (s.scheduled d.fit d.small hk).bound
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hb] with z hz ht
  exact fun hf => (ht hf hz).1

theorem old_zero (hk : k ≤ endIndex) (hi : i ≤ k) (hl : l < level s N θ k)
    (hh : d.FrozenHigh X 256 0 c)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) (hH : 0 ≤ H) :
    Guard (μ₀) ((h₀).frozen_touch l)
      (d.frozenSensor (hi.trans hk) X l) (Real.exp (δ*A)*H) := by
  have ht := hl.trans_le (s.scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,_,hy⟩ := d.frozen_sensor_envelope (hi.trans hk) ht hp (by decide) hh hm ha
  have hs := hY.limit (by decide : 128 ≤ 256)
  rw [mul_zero] at hs
  let G := fun z => ‖hs.measured.mk _ z‖
  have hg : Measurable G := hs.measured.stronglyMeasurable_mk.measurable.norm
  have hn : ∀ z, 0 ≤ G z := fun z => norm_nonneg _
  refine ⟨fun z _ => G z,hg.comp measurable_fst,fun z _ => hn z,fun z => ⟨G z,fun _ => le_rfl⟩,?_,?_⟩
  · intro x
    have hu := hs.major hg.aestronglyMeasurable (hs.measured.ae_eq_mk.mono fun z hz => by
      change ‖‖hs.measured.mk _ z‖‖ ≤ _
      rw [norm_norm,←hz])
    exact (hu.mono_measure Measure.restrict_le_self).mono (by positivity)
  filter_upwards [ae_restrict_of_ae hy,ae_restrict_of_ae hs.measured.ae_eq_mk]
    with z hz hmk
  intro x _
  exact (hz x).trans ((Real.le_norm_self _).trans_eq (congrArg norm hmk))

theorem old_step (hr : d.Retention) (hs : d.SafeCost) (hj : j < endIndex)
    (hw : w ∈ Plate β J A) (hn : ((j+1:ℕ):ℝ) ≤ A)
    (hc : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hm : |M| ≤ A) (hH : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hf : (σ₀) ≤ Real.exp (13*A)*H)
    (hp : Price A (p+4) 15) (hs₀ : ShiftBudget A p (p+4) δ)
    (hd : ∀ i, j-p ≤ i → i ≤ j → (load₀).D i X ≤ A^p * H)
    (he : MeasurableSet E) (ht : RateProbes s K)
    (hg : Regime C N θ)
    (hφ : 2*φ.radius ≤ A) (hm' : m.d.φ.radius ≤ A) (hd' : m.dependency ≤ A)
    (hs' : d.UniformGradient (j+1) ht (stripRate δ) E)
    (hl : l ∈ between s N θ j) (hi : i ≤ j+1) (hi' : j ≤ i+p) :
    Guard (d.frozenPointLaw (j+1)) (fun x => (h₀).frozen_touch l x \ E)
      (d.movingRate hj X hi l) (Real.exp (δ*A/2)*H) := by
  have h := d.retained_register hr hs hj hl hw hn hc hm (le_refl 10) hH hv hf hp hd
  have hb := d.lag_radii (r:=p+1) hj hg hw hn (Finset.mem_Ico.mp hl).2
    hφ hm' hd' (le_refl (p+4)) (by omega : j+1 ≤ i+(p+1))
  exact d.movingControl h hi (by omega) hs₀ hH hf ht he hb hs'

end Board
end Gauge
end Critical.Shield.Method.Vary
