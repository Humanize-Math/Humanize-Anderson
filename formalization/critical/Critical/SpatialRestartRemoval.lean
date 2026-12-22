import Critical.SpatialRestartUndivided

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartRemovalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartRemovalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartRemovalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "ε₀" => Real.exp (-22*A)
local notation "sample" => (ℕ → Ω)
variable {b₁ b₂ : ℝ}

/-- The coupled test need only hold off a small subset of the pair
space. No independence of the exceptional set is required. -/
structure RegularCell (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) (x : UnitTorus)
    (ρ b₁ b₂ : ℝ) where
  Y : (sample) → (PT) → ℝ
  Z : (sample) × (sample) → ℝ
  bad : Set ((sample) × (sample))
  measurable : MeasurableSet bad
  price : (twins W (Metric.closedBall x ρ)).real bad ≤
    Real.exp (-256*((historyExponent m+63)*A))
  small : Shot.JointEstimate ν₀ 128 Y b₁
  large : Shot.JointEstimate ν₀ 256 Y b₂
  error : Bound (twins W (Metric.closedBall x ρ)) 128 Z (ε₀)
  comparison : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), z ∉ bad →
    ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ∀ᵐ p ∂volume.restrict (Shot.cube (rad k) (M*Real.log N) x),
        ‖d.oldPulse hk hi X z.1 p - d.oldDifference hk hi X z.1 p‖ ≤
          scaling w A (r₀) X * (‖Y z.2 p‖ + ‖Z z‖)

set_option Elab.async false in
theorem remove_exception {hk : k ≤ endIndex} {x : UnitTorus}
    (h : d.RegularCell hk X lo x ρ b₁ b₂) (hr : d.ThermalReserve 256) (hl : lo ≤ k) :
    Nonempty (d.CoupledCell hk X lo x ρ b₁ b₂ ((ε₀)+(ε₀))) := by
  let μ := twins W (Metric.closedBall x ρ)
  have he : MeasurePreserving Prod.fst μ ν₀ := Twin.first _ _
  obtain ⟨Q,hQ,hq⟩ := d.full_envelope hr (by decide) hk X
  have hh := ((hQ.lift _ he).short _ h.price).indicator h.measurable
  rw [←Real.exp_add,show (historyExponent m+41)*A + -((historyExponent m+63)*A) =
    -22*A by ring] at hh
  let V (z : (sample) × (sample)) := ‖h.Z z‖ + ‖h.bad.indicator (Q ∘ Prod.fst) z‖
  have hv : Bound μ 128 V ((ε₀)+(ε₀)) := h.error.norm.add hh.norm (by decide)
  refine ⟨⟨h.Y,fun z _ => V z,h.small,h.large,⟨?_,fun _ => hv⟩,?_⟩⟩
  · intro ν hν
    exact hv.measured.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν:=ν))
  filter_upwards [h.comparison,he.quasiMeasurePreserving.ae hq] with z hz hz'
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hn : ‖V z‖ = V z := Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases hb : z ∈ h.bad
  · refine ⟨k,hl,le_rfl,.of_forall fun p => (norm_sub_le _ _).trans ((hz' p).trans ?_)⟩
    rw [hn]
    unfold V
    rw [Set.indicator_of_mem hb,Function.comp_apply]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (norm_nonneg _)
      (le_add_of_nonneg_left (norm_nonneg _))) hσ.le
  obtain ⟨i,hi,hu,hp⟩ := hz hb
  refine ⟨i,hi,hu,?_⟩
  filter_upwards [hp] with p ht
  rw [hn]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _))) hσ.le)


end Board
end Gauge
end Critical.Shield.Method.Vary
