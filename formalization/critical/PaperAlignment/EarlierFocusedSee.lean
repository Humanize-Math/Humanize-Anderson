import PaperAlignment.EarlierFocusedBid

/-! Both marginal tails and the local charge are integrable before the choice of gap. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSeeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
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

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν C₀ C₁ : ℝ} {hk₀ : k < endIndex}
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))

def jumpAmount (n : ℕ) (g T H : ℝ) :=
  ‖g‖ * T + 2*(((2*(2*n)+1:ℕ):ℝ)*H)

def JumpTwins (d : Board s w N θ M) (e : s.Shot y) (hk₀ : k < endIndex) (X : TangentV)
    (ν : ℝ) (n : ℕ) (p : PT) (b : UnitTorus) (U E Z K : ℝ)
    (D D' : Set (ℕ → Ω)) :=
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let μ := (twins W (testing U b)).restrict (S ×ˢ S)
  ∃ V : pairμ → ℝ, Bound μ 128 V Z ∧
    ∀ᵐ z ∂μ, z.1 ∈ d.good → z.2 ∈ d.good →
      z.1 ∉ D → z.2 ∉ D → z.1 ∉ D' → z.2 ∉ D' →
      d.JumpAssessed e hk₀ X ν n p z.1 z.2 (U/focusDivisor n) E (V z) K

theorem jump_collect {hk₀ : k < endIndex} {e : s.Shot y} {X : TangentV} {H₁ : ℝ}
    {D D' : Set (ℕ → Ω)}
    (hs : Alarm.Thermal.Slender y) (hU : 0 ≤ U) (hS : U ≤ A^2*Real.exp y)
    (hE : Real.exp (-A) ≤ E) (hm : d.JumpMistPaid y hk₀ X ν n H₁)
    (h : d.FocusTwins e hk₀ X ν n p p.2 b U E Z G L C₀ C₁ D D') :
    d.JumpTwins e hk₀ X ν n p b U E
      (jumpAmount n (focusGrowth q.setup.M G L C₀ n) Z H₁)
      ‖focusChange q.setup.M G L C₁ n‖ D D' := by
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨T,hT,ht⟩ := hm
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  have hc := (rawInfo W (testing U b)).le
  have h₁ := Twin.first ν₀ hc
  have h₂ := Twin.second ν₀ hc
  have hb := (hT.norm.lift _ h₁).add (hT.norm.lift _ h₂) (by decide)
  rw [←two_mul] at hb
  have hh := (hV.norm.scale (focusGrowth q.setup.M G L C₀ n)).norm.add
    (hb.mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))) (by decide)
  have hS' := d.room.self_of_nhds.safe_meas e.bound
  refine ⟨_,hh,?_⟩
  filter_upwards [hv,ae_restrict_mem (hS'.prod hS'),
    ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae ht),
    ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae ht)] with z hv hz ht ht' h₃ h₄ h₅ h₆ h₇ h₈
  have hR := div_nonneg hU (focus_divisor_pos n).le
  have hR' := (div_le_self hU (by linarith only [focus_divisor n] : 1 ≤ focusDivisor n)).trans hS
  rw [norm_smul,norm_norm]
  exact jump_assess hs hR hR' hE (hv h₃ h₄ h₅ h₆ h₇ h₈) (T:=T) fun v h => by
    rcases h with rfl | rfl
    · exact ht hz.1
    exact ht' hz.2

end Board
end Gauge
end Critical.Shield.Method.Vary