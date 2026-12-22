import PaperAlignment.EarlierPanelCover
import Critical.AnnulusFreeRareRecall

/-! Current height normalization including the null physical tangent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X





open Tangent.Match

def EarlierSupported {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (p : PT) (u H : ℝ) : Prop :=
  ∃ V : (ℕ → Ω) → ℝ, Bound ν₀ 128 V
    (earlierPanelAmount g A n (largePower θ (chosenPower Z) (2*n)) u (d.paperMajor X H k) (H*Real.exp (-K₂*A))) ∧
    ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      z ∈ d.good → ∀ z' : ℕ → Ω,
      (∀ x ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g x z z') →
      ‖d.pointOld e hi X z p‖ ≤ V z

theorem earlier_supported_idle {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (p : PT)
    {u H : ℝ} (hH : 0 ≤ H) (hv : forward (r₀) w.2.1.2.1 X = 0) :
    EarlierSupported t p u H := by
  have hh := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  have hc := radialCost_nn (half_pos g.hκ)
  have hA := s.pos
  refine ⟨_,(Bound.zero (H:=ℝ)).mono ?_,?_⟩
  · unfold earlierPanelAmount earlierPanelPrice
    positivity
  let I := Fin (2*(2*n)+1)
  have hi (a : I) : candidate θ (chosenPower Z) k a ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
  filter_upwards [ae_all_iff.mpr (fun a : I => d.prior_idle (hi a) (hi a) hv)] with z hz a j hj _ _ _
  rw [d.point_norm e hj X z p,hz a]
  simp

theorem earlier_supported_live {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (p : PT)
    {u H : ℝ} (hH : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H) (hv : forward (r₀) w.2.1.2.1 X ≠ 0)
    (h : PanelCover t p u H) : EarlierSupported t p u H := by
  obtain ⟨V,hV,hv'⟩ := h
  exact ⟨V,hV.mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((balancing_norm (w:=w) s.pos.le hv).trans hH) (Real.exp_pos _).le)),hv'⟩

#print axioms earlier_supported_idle
end Board
end Gauge
end Critical.Shield.Method.Vary