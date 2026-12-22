import Critical.TangentThermalPrebridge
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalLimitsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def cross (hi : i ≤ endIndex) (X : TangentV) (F G : (ℕ → Ω) → H₀) (z : ℕ → Ω) :=
  (((d.site hi).base^2:ℝ):ℂ)*⟪F z,d.current hi hi X z (G z)⟫_ℂ

theorem cross_price (hi : i ≤ endIndex) (X : TangentV) {κ D t : ℝ}
    (hμ : μ ≤ ((ν₀).restrict ((h₀).safe (indices i))))
    (hκ : 0 < κ) (hu : A^2*Real.exp t ≤ 1) (hD : 0 ≤ D)
    {F G : (ℕ → Ω) → H₀} {x y : UnitTorus}
    (hF : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (d.site hi).positive) (F z) x (A^2*Real.exp t)
      κ (D*A/(d.site hi).S^2))
    (hG : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (d.site hi).positive) (G z) y (A^2*Real.exp t)
      κ (D*A/(d.site hi).S^2)) :
    Capped μ 128 (d.cross hi X F G)
      ((D^2*radialCost hκ)*A^10*(radiusTime t/(d.site hi).S)^5*d.charge hi X/radiusTime t^3) := by
  let b := d.site hi
  have hv := b.positive
  have ha := s.pos
  have hr : 0 < A^2*Real.exp t := by positivity
  have he : 0 ≤ D*A/b.S^2 := by positivity
  have hz := d.charged_pair hi X hμ hκ hr hu he he hF hG
  have hb : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  refine (hz.weighted (g := d.cross hi X F G) (inv_nonneg.mpr hv.le) ?_).mono ?_
  · filter_upwards with z
    unfold cross
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg b.positive.le _),
        ← mul_assoc,show b.S⁻¹*b.S^3 = b.S^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change b.S⁻¹*(D*A/b.S^2*(D*A/b.S^2)*(radialCost hκ*(A^2*Real.exp t)^4*d.charge hi X)) ≤
      D^2*radialCost hκ*A^10*(radiusTime t/b.S)^5*d.charge hi X/radiusTime t^3
    unfold radiusTime
    exact le_of_eq (by field_simp; ring)

variable {d}
theorem Scalable.old_charge (h : d.Scalable X H c)
    (hi : i ≤ endIndex) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 128 Y (3*Real.exp (c*A)*H) ∧
      ∀ᵐ z ∂ν₀, ‖Trajectory.Body.kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ +
        ‖d.force hi hi X z‖ ≤ Y z := by
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  let v := forward (r₀) w.2.1.2.1 X
  let L := Real.exp (c*A)*H
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp := (norm_nonneg _).trans hk
  have hs := s.scheduled d.fit d.small hi
  obtain ⟨Y,hY,hy⟩ := (h.2.1 _ hs.bound).sub (h.2.2 hi _ hs.bound) (by decide)
  refine ⟨fun z => L+Y z,((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add hY
    (by decide)).mono (by unfold L;linarith),?_⟩
  rw [←d.supplied_level]
  filter_upwards [hy] with z hz
  have he (T : Op) : (a:ℂ) • T = a • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  refine add_le_add hk ?_
  simp only [Board.supplied, Room.correctedJet]
  rw [he]
  exact hz

end Board
end Gauge
end Critical.Shield.Method.Vary
