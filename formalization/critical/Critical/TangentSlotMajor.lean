import Critical.TangentSlotTwinEntry
import Critical.TangentSlotAbsorb
import Critical.AnnulusFrozenExponent
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotMajorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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

local instance slotMajorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotMajorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

open Alarm.OffBall.Collar

local notation "window₀" => A^4*(t₀)


open Shot

local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X

theorem paused_amplitude (hk : k ≤ endIndex) (hi : i < s.grid.k) (ha : 1 ≤ A)
    (hc : 0 ≤ c) (h : d.FrozenHigh X 256 (σ₀) c) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 256 U (Real.exp ((c+3)*A)) ∧ ∀ᵐ z ∂ν₀,
      1+‖kinetic (v₀).2.1‖+‖d.frozenState hk X z i‖ ≤ ‖U z‖ := by
  have hs : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : ‖kinetic (v₀).2.1‖ ≤ Real.exp (c*A) := by
    apply le_of_mul_le_mul_left _ hs
    rw [slope_matrix,mul_comm (σ₀)]
    let V := forward (r₀) w.2.1.2.1 X
    exact (norm_snd_le V.2.1.2).trans
      ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans h.1)))
  obtain ⟨Y,hY,hy⟩ := (h.2.1 i hi.le).add (h.2.2 hk i hi.le) (by decide)
  have he : 1 ≤ Real.exp (c*A) := Real.one_le_exp_iff.mpr (mul_nonneg hc s.pos.le)
  have h₁ : Bound ν₀ 256 (fun _ => 1+‖kinetic (v₀).2.1‖) (2*Real.exp (c*A)) :=
    Bound.constant (by rw [Real.norm_of_nonneg (by positivity)]; linarith only [hv,he])
  have h₂ : Bound ν₀ 256 (fun z => (σ₀)⁻¹ • Y z) (2*Real.exp (c*A)) := by
    refine (hY.scale (σ₀)⁻¹).mono ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_le_iff₀ hs]
    exact le_of_eq (by ring)
  refine ⟨_,(h₁.add h₂ (by decide)).mono ?_,?_⟩
  · rw [show (c+3)*A = 3*A+c*A by ring,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right
      (show 4 ≤ Real.exp (3*A) by linarith only [ha,Real.add_one_le_exp (3*A)])
      (Real.exp_pos (c*A)).le]
  filter_upwards [hy] with z hz
  refine le_trans (add_le_add le_rfl ?_) (le_abs_self _)
  rw [smul_eq_mul,le_inv_mul_iff₀ hs]
  rw [←Real.norm_of_nonneg hs.le,←_root_.norm_smul (σ₀) (d.frozenState hk X z i),
    frozenState,smul_add]
  exact hz

theorem paused_high (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {b : ℝ} (hb : 0 < b) (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 → ∀ X,
      d.FrozenHigh X 256 (scaling w A (Tangent.Radii.radius N A θ 0) X)
        (frozenExponent q m.H K) := by
  filter_upwards [frozen_high_explicit W φ m B hb hL (by decide : 0 < 128)] with N h
  intro A θ M w s d ha hg X
  let r := Tangent.Radii.radius N A θ 0
  have hs : 0 < scaling w A r X := Shot.factor_pos _ _ _ _
  have hp := s.pos
  have he : 1 ≤ Real.exp (13*A) := Real.one_le_exp_iff.mpr (by positivity)
  refine h d ha hg X ?_ (fun _ => le_mul_of_one_le_left hs.le he)
  rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
  change ‖forward r w.2.1.2.1 X‖/Real.exp (13*A) ≤ scaling w A r X
  unfold scaling Shot.factor
  split
  · rename_i h
    rw [h,norm_zero,zero_div]; exact zero_le_one
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _)
    (Real.exp_le_exp.mpr (by linarith only [hp]))).trans (le_max_right _ _)

end Board
end Gauge
end Critical.Shield.Method.Vary
