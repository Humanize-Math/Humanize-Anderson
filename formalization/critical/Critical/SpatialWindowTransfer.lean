import Critical.SpatialWindowMoving

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



local instance spatialWindowTransferSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowTransferBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {δ : ℝ}
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)



theorem sensor_change (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (hl : l < s.grid.k)
    (z : ℕ → Ω) (x : UnitTorus) :
    d.frozenSensor (hi.trans hk) X l z x ≤
      d.frozenSensor hk X l z x + d.movingRate hk X hi l z x := by
  let T := d.frozenState (hi.trans hk) X z l
  let U := d.frozenMotion hk X l z - d.frozenMotion (hi.trans hk) X l z
  have h₁ : d.frozenState hk X z l = T+U := by
    unfold T U frozenState
    abel
  have h₂ : (h₀).frozenVectorRate l z (passing w A (r₀) X) (T+U) x =
      (h₀).frozenVectorRate l z (passing w A (r₀) X) T x +
      (h₀).frozenVectorRate l z 0 U x :=
    funext fun _ => (h₀).frozen_slope_add hl z _ _ _ _ _
  unfold frozenSensor movingRate
  rw [h₁,h₂,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Shot.factor_pos _ _ _ _).le
  have he := norm_sub_le ((h₀).frozenVectorRate l z (passing w A (r₀) X) T x +
    (h₀).frozenVectorRate l z 0 U x) ((h₀).frozenVectorRate l z 0 U x)
  rw [add_sub_cancel_right] at he
  exact he

private theorem transfer_fee {A : ℝ} (ha : 1 ≤ A) (he : 8 ≤ δ*A) (hh : 0 ≤ H) :
    (2*((A^32)⁻¹*H)+Real.exp (δ*A/2)*H) + Real.exp (-A)*H ≤ Real.exp (δ*A)*H := by
  have hn : (A^32)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [ha]))
  have hf : 4 ≤ Real.exp (δ*A/2) := by
    linarith only [Real.add_one_le_exp (δ*A/2),he]
  rw [← mul_assoc,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ hh
  have hu : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ha])
  conv_rhs => rw [show δ*A=δ*A/2+δ*A/2 by ring,Real.exp_add]
  nlinarith only [hn,hf,hu]

theorem lagged_control_at (hk : k ≤ endIndex) (hi : i ≤ k) (hl : l < level s N θ k)
    (hh : d.FrozenHigh X 256 H c)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    (hA : 8 ≤ δ*A) (hr : d.FrozenPrice hk X l H c)
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+11)*A)))
    (hs : Guard (μ₀) (fun x => (h₀).frozen_touch l x \ E)
      (d.movingRate hk X hi l) (Real.exp (δ*A/2)*H)) :
    Guard (μ₀) ((h₀).frozen_touch l)
      (d.frozenSensor (hi.trans hk) X l) (Real.exp (δ*A)*H) := by
  have hn : Guard (μ₀) (fun x => (h₀).frozen_touch l x \ E)
      (d.frozenSensor hk X l) (2*((A^32)⁻¹*H)) := by
    obtain ⟨F,hF,hg,hu,hv,hw⟩ := d.frozen_fill hk hl hh hp hm ha hb hr
    exact ⟨F,hF,hg,hu,hv,hw.mono fun _ hz x hx => hz x hx.1⟩
  obtain ⟨F,hF,h₁,h₂,h₃,h₄⟩ := hn.add hs
  have ht := hl.trans_le (s.scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,_,hy⟩ := d.frozen_sensor_envelope (hi.trans hk) ht hp (by decide) hh hm ha
  have hx := (hY.short E he).indicator hE
  let G := fun z => ‖hx.measured.mk _ z‖
  have hg : Measurable G := hx.measured.stronglyMeasurable_mk.measurable.norm
  have hn : ∀ z, 0 ≤ G z := fun z => norm_nonneg _
  refine ⟨fun z y => F z y + G z,hF.add (hg.comp measurable_fst),
    fun z x => add_nonneg (h₁ z x) (hn z),?_,?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := h₂ z
    exact ⟨b+G z,fun x => add_le_add (hb x) le_rfl⟩
  · intro x
    have hu : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
    have hg' := hx.major hg.aestronglyMeasurable (hx.measured.ae_eq_mk.mono fun z hz => by
      change ‖‖hx.measured.mk _ z‖‖ ≤ _
      rw [norm_norm,←hz])
    refine ((h₃ x).add (hg'.mono_measure Measure.restrict_le_self) (by decide)).mono ?_
    refine le_trans (add_le_add le_rfl ?_) (transfer_fee (by linarith only [s.large] : 1 ≤ A) hA hu)
    rw [mul_right_comm _ H,←Real.exp_add,show (c+10)*A + -((c+11)*A) = -A by ring]
  · filter_upwards [h₄,ae_restrict_of_ae hy,ae_restrict_of_ae hx.measured.ae_eq_mk]
      with z hz hz' hmk
    intro x h₅
    by_cases h : z ∈ E
    · refine (hz' x).trans ((le_abs_self _).trans ?_)
      refine (le_of_eq ?_).trans (le_add_of_nonneg_left (h₁ z x))
      unfold G
      rw [←hmk,indicator_of_mem h,Real.norm_eq_abs]
    exact (d.sensor_change hk hi X ht z x).trans <| (hz x ⟨h₅,h⟩).trans (le_add_of_nonneg_right (hn _))

end Board
end Gauge
end Critical.Shield.Method.Vary
