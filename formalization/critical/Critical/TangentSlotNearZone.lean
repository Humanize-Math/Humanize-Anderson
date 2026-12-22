import Critical.TangentSlotNear
import Critical.TangentFlowSpaceWindow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearZoneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearZoneSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearZoneBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



def nearThreshold (m : Method q.setup) (φ : UnitTorusMollifier) (M : ℝ) :=
  8*(16*|M|+2*φ.radius + m.d.φ.radius + 2)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem nearThreshold_pos (m : Method q.setup) (φ : UnitTorusMollifier) (M : ℝ) :
    0 < nearThreshold m φ M := by
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  unfold nearThreshold
  positivity

theorem near_zone (h : Regime C N θ) (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) {S F : ℝ}
    (ht : rad k ≤ Real.sqrt S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (x : UnitTorus) :
    let V := (d.motion hk X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x R), ∀ b ≤ i, ∀ y, dist y x ≤ R/2 →
      (h₀).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  let L := N^(θ/2)+Real.log N
  let δ := F*L/4
  have hn := d.fit.positive
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  have hlog := Real.log_pos hn
  have hc : 1 ≤ N^(θ/2) := Real.one_le_rpow hn.le (by positivity)
  have he : 1 ≤ L := hc.trans (le_add_of_nonneg_right hlog.le)
  have hF' := (nearThreshold_pos m φ M).trans_le hF
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : nearThreshold m φ M ≤ F*L :=
    hF.trans (le_mul_of_one_le_right hF'.le he)
  have h₂ : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ/2 := by
    have hu := mul_le_mul_of_nonneg_right hF (zero_le_one.trans he)
    have h₃ := Nat.floor_le (by positivity : 0 ≤ N^(θ/2)/2)
    have h₄ : M*Real.log N ≤ |M| * L :=
      mul_le_mul (le_abs_self M) (le_add_of_nonneg_left (zero_le_one.trans hc))
        hlog.le (abs_nonneg _)
    change ((⌊N^(θ/2)/2⌋₊:ℕ):ℝ) ≤ _ at h₃
    change 16*(M*Real.log N)+2*((⌊N^(θ/2)/2⌋₊:ℕ):ℝ)+1 ≤ δ/2
    have h₅ : N^(θ/2) ≤ L := le_add_of_nonneg_right hlog.le
    unfold δ
    unfold nearThreshold at hu
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 2))
    have h₆ : 0 ≤ (2*φ.radius + m.d.φ.radius)*L :=
      mul_nonneg (by positivity) (zero_le_one.trans he)
    linear_combination 16*h₄ + 2*h₃ + h₅ + he + h₆
  have h₇ : 16*|M|+2*φ.radius + m.d.φ.radius + 2 ≤ δ/2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 2))
    unfold nearThreshold
    exact le_of_eq (by ring)
  refine d.near_directions hk X hi hw h₂ (le_trans ?_ h₇) (le_trans ?_ h₇) ?_ x
  · linarith only [hm,abs_nonneg M]
  · linarith only [hφ,abs_nonneg M]
  intro a
  have hh := a.isLt.trans_le hk
  have h₃ := (d.fit.site_le h a.isLt.le hk).trans ht
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  have h₅ : 4*δ*Real.sqrt S ≤ R := by
    rw [show 4*δ=F*L by unfold δ;ring]
    exact hr
  rw [div_right_comm δ 2,div_eq_mul_inv _ (lattice N A θ k a:ℝ),lattice,inv_order hh]
  linarith only [h₄,h₅,mul_nonneg hδ.le (Real.sqrt_nonneg S)]

end Board
end Gauge
end Critical.Shield.Method.Vary

