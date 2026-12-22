import PaperAlignment.PowerLensContactCellPrice

/-! The exact old velocity in a cell, under any polynomial union of later
    physical events. Neither the order nor the Gaussian velocity is changed. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactCell : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall
variable [HeatRatio]
variable {r D γ : ℝ} {a v o : ℕ}

theorem cell_order_256 {V : Type} [NormedAddCommGroup V] {Y : (ℕ → Ω) → V}
    (h : BoundUpTo ν₀ (2*128) Y H) : Bound ν₀ 256 Y H := by
  obtain ⟨hl,hu⟩ := h.2 ((256:ℕ):ℝ) (by norm_num)
  rw [ENNReal.ofReal_natCast] at hl hu
  exact ⟨h.1,hl.1,hu⟩

def LensMotionCut (d : Board s w N θ M) (X : TangentV) (H : ℝ) (a v o : ℕ) :=
  ∀ {k j} (_hk : k ≤ endIndex) (hj : j < endIndex) {y : ℝ},
    rad k ≤ Real.exp y → Real.exp y ≤ A^a*rad j → y ≤ -β*A →
    ∀ {r : ℝ}, 0 < r → r ≤ Real.exp y →
      2*r + motionWindow M N θ * rad j ≤ Real.exp y/A^20 →
    ∀ (b : Seed.Cover r) (l : Fin b.n) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
       (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
       Bound ν₀ 128 ((⋃ l ∈ I, T l).indicator (fun z => crudeCell b l (d.annularVelocity hj X z)))
         ((A^v)⁻¹*d.mildFullMajor hσ X H k)

theorem lens_motion_cut (uσ : σ ≤ 1/100)
    (hreg : Regime C N θ) (hn : 100 ≤ Real.log N) (hl : Real.log N ≤ N^(θ/2))
    (hr : ContactReady A c γ (3*a+8) (v+o)) (hH : 0 ≤ H)
    (hg : 0 < w.2.1.2.1) (hg' : 1 ≤ A*w.2.1.2.1)
    (hp : d.ShortPointOrders hσ X 128 (Real.exp (c*A)*H))
    (hc : d.AllCellOrders X 128 (Real.exp (c*A)*H))
    (hm : ∀ {j} (hj : j < endIndex), d.MotionPaid hj X (A^6*H))
    (he : d.LensSmallRates (128*((↑(3*a+8):ℝ)+(↑(v+o):ℝ)+3)) (256*(c+4))) :
    d.LensMotionCut hσ X H a v o := by
  intro k j hk hj y hs hu hy r hr₀ hr' hw b l ι I T hI hT
  let V (z : ℕ → Ω) := crudeCell b l (d.annularVelocity hj X z)
  have heq : ∀ᵐ z ∂Twin.law ν₀ (rawInfo W (Metric.closedBall (b.center l) (Real.exp y/A^20))).le,
      V z.1 = V z.2 := by
    filter_upwards [d.earlier_velocity_inner b hj X hreg d.fit.power hl (b.center l)
      (by norm_num : (2:ℝ) ≤ 2) hr₀ hw] with z hz
    exact hz l (by rw [dist_self]; positivity)
  have h₁ := (hm hj hr₀ b l).mono
    (d.lens_cell_price hσ uσ hj hk hH hs hu hr₀ hr' hg hg' hp)
  have h₂ : Bound ν₀ 256 V (Real.exp (c*A)*H) := cell_order_256 (hc hj b l)
  have hQ := d.contact_q_positive hσ hk X hH hn
  have hv : 0 ≤ Real.exp (-3*A)*H := mul_nonneg (Real.exp_pos _).le hH
  have h₃ := h₁.mono (le_add_of_nonneg_right hv)
  have h₄ := h₂.mono (le_add_of_nonneg_right hv)
  refine contact_union I T s.pos hQ.1 hI h₁.measured ?_
  intro i hi
  obtain ⟨hS,hgo⟩ := he y hy (hT i hi)
  have h₅ := contact_twin_condition _ s.pos hS (hgo (b.center l) _ le_rfl) heq h₃ h₄
  exact ⟨hS,h₅.mono ((le_add_of_nonneg_right hv).trans (hr hQ.1 hH hQ.2).2)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
