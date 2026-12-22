import PaperAlignment.EarlierUniReserve
import PaperAlignment.EarlierBriefWarmRow

/-! Linear observation and terminal jump on the full perturbation space, with the physical mist scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniJumpUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

def uniReport (hi : i ≤ endIndex) (hσ : 0 < σ) : EP →ₗ[ℝ] (PT → ℂ) where
  toFun O := Reading.shortReport (d.site hi).positive hσ O.1
  map_add' O O' := by
    funext u
    simp only [Prod.fst_add,Reading.short_report_pulse,ContinuousLinearMap.add_apply,
      inner_add_right,mul_add,Pi.add_apply]
  map_smul' c O := by
    funext u
    simp only [RingHom.id_apply,Prod.smul_fst,Reading.short_report_pulse,ContinuousLinearMap.smul_apply,
      Pi.smul_apply,←Complex.coe_smul,inner_smul_right,smul_eq_mul]
    ring

theorem uni_report_continuous (hi : i ≤ endIndex) (hσ : 0 < σ) (O : EP) :
    Continuous (d.uniReport hi hσ O) :=
  continuous_const.mul (continuous_physicalHeatSmoothedKernel (mul_pos hσ (d.site hi).positive) O.1)

def uniJump (i : ℕ) (v : ℕ → Ω) : EP →ₗ[ℝ] Op :=
  -(d.uniPrefixMap i v e.bound)

def uniRead (i : ℕ) (v : ℕ → Ω) (hσ : 0 < σ) (p : PT) : EP →ₗ[ℝ] ℂ where
  toFun O := Reading.shortJump (d.point e) hσ v (d.uniJump e i v O) p
  map_add' _ _ := by
    simp only [Reading.shortJump,map_add,ContinuousLinearMap.add_apply,inner_add_right,mul_add]
  map_smul' c O := by
    rw [map_smul]
    simp only [Reading.shortJump,RingHom.id_apply,ContinuousLinearMap.smul_apply,
      ←Complex.coe_smul,inner_smul_right,smul_eq_mul]
    ring

def uniMist (i : ℕ) (v : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (O : EP) :=
  ‖d.uniJump e i v O‖ * Real.exp (-(lensDecay q hσ uσ/2*(A^2/10)))

theorem uni_mist_cost (i : ℕ) (v : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) :
    Cost (d.uniMist e i v hσ uσ) :=
  (Cost.of_norm (d.uniJump e i v)).right (Real.exp_pos _).le

theorem uni_jump_physical (hi : i ≤ endIndex) (X : TangentV) (v : ℕ → Ω) :
    d.uniJump e i v (d.uniPhysical hi X v) = d.jumpOperator y hi X v := by
  change -d.uniPrefix i v (d.uniPhysical hi X v) (obs) = _
  rw [d.uni_physical_prefix hi X v e.bound,jumpOperator,neg_smul]
  rfl

theorem uni_read_physical (hi : i ≤ endIndex) (X : TangentV) (v : ℕ → Ω) (hσ : 0 < σ) (p : PT) :
    d.uniRead e i v hσ p (d.uniPhysical hi X v) = d.shortJumpEdge e hσ hi X v p := by
  change Reading.shortJump (d.point e) hσ v (d.uniJump e i v (d.uniPhysical hi X v)) p = _
  rw [d.uni_jump_physical];rfl

theorem uni_mist_physical (hi : i ≤ endIndex) (X : TangentV) (v : ℕ → Ω)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) :
    d.uniMist e i v hσ uσ (d.uniPhysical hi X v) = d.mildMist hσ uσ y hi X v := by
  rw [uniMist,d.uni_jump_physical];rfl

variable {d} {e}

theorem uni_mild_edge {Y : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (hs : Alarm.Thermal.Slender y)
    (hY : 0 ≤ Y) (hu : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i v O) (Y/(d.point e).S))
    (ht : d.uniMist e i v hσ uσ O ≤ Y) :
    ‖d.uniRead e i v hσ p O‖ ≤ briefGain q hσ uσ * Y := by
  obtain ⟨_,hd,hf₀⟩ := d.lens_columns e hσ uσ hs v
  have hf := fun u => (hf₀ u).2
  have ha := (d.point e).positive
  have ht' : ‖d.uniJump e i v O‖ *
      Real.exp (-(lensDecay q hσ uσ/2*((A^2*Real.exp y)/Real.exp y/10))) ≤ Y/(d.point e).S := by
    rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    exact ht.trans ((le_div_iff₀ ha).mpr (mul_le_of_le_one_right hY (d.earlier_columns e hs v).2.2.1))
  have hh := mild_jump_one hσ (a:=d.point e) (p:=p) (Real.exp_pos _) (by positivity)
    (by rw [dist_self];positivity) hd.le (by positivity) hu hf ht'
  rw [mul_div_cancel₀ _ ha.ne'] at hh
  exact hh


end Board
end Gauge
end Critical.Shield.Method.Vary
end