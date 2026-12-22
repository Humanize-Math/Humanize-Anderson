import PaperAlignment.PowerLensContactPrice
import PaperAlignment.PowerLensProjectionRaw

/-! Exact-order suppression for the true old entry before a restart. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactApply : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Alarm.OffBall Alarm.OffBall.Source
open scoped ENNReal
variable {D γ : ℝ} {a v : ℕ}

theorem order_256 {V : (ℕ → Ω) → ℂ} (h : BoundUpTo ν₀ (2*128) V H) :
    Bound ν₀ 256 V H := by
  obtain ⟨hl,hu⟩ := h.2 ((256:ℕ):ℝ) (by norm_num)
  rw [ENNReal.ofReal_natCast] at hl hu
  exact ⟨h.1,hl.1,hu⟩

def ContactReady (A c γ : ℝ) (a v : ℕ) :=
  ∀ {H D : ℝ}, 0 ≤ H → 0 ≤ D → D ≤ Real.exp A*H →
      Real.exp (c*A-γ*(16*A^2))*D ≤ Real.exp (-3*A)*D ∧
      A^(-(128*((a:ℝ)+v+3))/128)*(A^a*H+Real.exp (-3*A)*D) +
        Real.exp (-(256*(c+4))*A/256)*(Real.exp (c*A)*D+Real.exp (-3*A)*D) +
        Real.exp (-3*A)*D ≤ (A^v)⁻¹*H

theorem contact_price_ready (a v : ℕ) {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) :
    ∀ᶠ A : ℝ in atTop, ContactReady A c γ a v := by
  filter_upwards [contact_price a v hc,eventually_ge_atTop ((c+3)/γ),
    eventually_ge_atTop (0:ℝ)] with A hp ha hA
  intro H D hH hD hd
  refine ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hD,hp hH hD hd⟩
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp ha) hA
  have hv := mul_nonneg hγ.le (sq_nonneg A)
  linarith only [hh,hv]

theorem contact_old_row
    (hr : ContactReady A c γ a v) (hD : 0 ≤ D) (hH : 0 ≤ H) (hd : D ≤ Real.exp A*H)
    (hp : d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D))
    (ht : d.ShortTailOrders hσ X 128 D γ c)
    (hk : k ≤ endIndex) (hj : j ≤ s.grid.k) (h : t ∈ s.grid.arc j)
    (hy : t ≤ -Critical.Budget.a*A) (hi : ∀ i < k, rad i ≤ Real.exp t) (p : PT)
    (hb : Bound ν₀ 128 (d.shortRowEntry hσ hk X hj h p) (A^a*H))
    {S : Set (ℕ → Ω)} (hs : MeasurableSet S)
    (he : Cloud.SmallConclusion ν₀ (rawInfo W (Metric.closedBall p.1 (16*A^2*Real.exp t))).space S
      A (128*((a:ℝ)+v+3)) (256*(c+4))) :
    Bound ν₀ 128 (S.indicator (d.shortRowEntry hσ hk X hj h p)) ((A^v)⁻¹*H) := by
  obtain ⟨hl,hc⟩ := hr hH hD hd
  obtain ⟨_,Y,hm,hY⟩ := ht hk hj h hy hi p (16*A^2) le_rfl
  have hv := (order_256 hY).mono hl
  have hi' := order_256 ((hp hk hj h).2 p)
  exact (contact_estimate s.pos hs he (fun {_} hR => sourceInfo_le_all _ (hm (measurable_norm hR))) hb hi' hv).mono hc

end Board
end Gauge
end Critical.Shield.Method.Vary
end
