import PaperAlignment.EarlierUniChain
import PaperAlignment.EarlierUniJump

/-! A single signed density acts on every admissible boundary row for the full sum of all intervening insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniSignedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance earlierUniSignedProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {δ₀ C₀ : ℝ} {Y₁ : EP → ℝ} {hσ : 0 < σ} {uσ : σ ≤ 1/100}

def UniAllPrefixes (d : Board s w N θ M) (hi : i ≤ endIndex) (v : ℕ → Ω) (hσ : 0 < σ)
    (x : UnitTorus) (y : ℝ) (a : EarlierDrift) (G : ℝ) (Y₁ : EP → ℝ) :=
  ∀ O, d.UniRule y hi v O →
    EarlierOn x (A^2*Real.exp y) (d.uniPrefix i v O (s.grid.firstFace y))
      (G*((d.uniProbe hσ hi x y a O + Y₁ O)/(Real.exp y)^2))

def UniSignedJump (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (v : ℕ → Ω)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (a : EarlierDrift) (G : ℝ) (Y₁ : EP → ℝ) (K : PT → ℂ) :=
  let c := briefGain q hσ uσ
  Integrable K ν₂ ∧ (∀ u, ‖K u‖ ≤ 2*(c*G*d.uniWeight hi p.2 y a u)) ∧
  ∀ O, d.UniRule y hi v O → Hermitian (d.uniReport hi hσ O) →
    ‖d.uniRead e i v hσ p O - (∫ u, K u * d.uniReport hi hσ O u ∂ν₂)‖ ≤
      2*(c*(G*Y₁ O + d.uniMist e i v hσ uσ O))

theorem uni_dominate {hi : i ≤ endIndex} {e : s.Shot y} (uσ : σ ≤ 1/100)
    (ht : Alarm.Thermal.Slender y) (hG : 0 ≤ G) (hY : Cost Y₁)
    (h : d.UniAllPrefixes hi v hσ p.2 y a G Y₁)
    (ho : d.UniRule y hi v O) :
    let c := briefGain q hσ uσ
    ‖d.uniRead e i v hσ p O‖ ≤
      (∫ u, c*G*d.uniWeight hi p.2 y a u * ‖d.uniReport hi hσ O u‖ ∂ν₂) +
      c*(G*Y₁ O + d.uniMist e i v hσ uσ O) := by
  intro c
  let V := d.uniProbe hσ hi p.2 y a O
  let D := d.uniMist e i v hσ uσ O
  have hD : 0 ≤ D := (d.uni_mist_cost e i v hσ uσ).nonneg O
  have hV : 0 ≤ V := uni_probe_nn
  have hT := hY.nonneg O
  let Y := G*(V+Y₁ O)+D
  have hY₀ : 0 ≤ Y := by unfold Y;positivity
  have hu : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i v O) (Y/(d.point e).S) := by
    have hh := (h O ho).scale (-1)
    rw [neg_one_smul,norm_neg,norm_one,one_mul] at hh
    refine hh.grow ?_
    rw [d.point_time,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (sq_nonneg _)
  have he := uni_mild_edge hσ uσ ht hY₀ hu
    (le_add_of_nonneg_left (by positivity : 0 ≤ G*(V+Y₁ O)))
  have hi' : (∫ u, c*G*d.uniWeight hi p.2 y a u * ‖d.uniReport hi hσ O u‖ ∂ν₂) = c*G*V := by
    rw [show V = ∫ u, d.uniWeight hi p.2 y a u * ‖d.uniReport hi hσ O u‖ ∂ν₂ from rfl,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    ring
  rw [hi']
  refine he.trans_eq ?_
  change c * (G*(V+Y₁ O)+D) = c*G*V + c*(G*Y₁ O + D)
  ring

theorem uni_signed_jump {hi : i ≤ endIndex} {e : s.Shot y} (uσ : σ ≤ 1/100)
    (ht : Alarm.Thermal.Slender y) (hG : 0 ≤ G) (hY : Cost Y₁)
    (h : d.UniAllPrefixes hi v hσ p.2 y a G Y₁) :
    ∃ K : PT → ℂ, d.UniSignedJump hi e v hσ uσ p a G Y₁ K := by
  let C := briefGain q hσ uσ
  let B := d.uniDomain y hi v
  let T := (d.uniReport hi hσ).comp B.subtype
  let L := (d.uniRead e i v hσ p).comp B.subtype
  let D := fun u => C*G*d.uniWeight hi p.2 y a u
  let R := fun O : B => C*(G*Y₁ O.val + d.uniMist e i v hσ uσ O.val)
  have hc : 0 ≤ C := by unfold C briefGain;positivity
  have hr : Cost R :=
    (((hY.factor hG).sum (d.uni_mist_cost e i v hσ uσ)).factor hc).compose B.subtype
  have hc' : Continuous D := by
    unfold D uniWeight stripWarmKernel stripEnvelope
    fun_prop
  have hn : ∀ u, 0 ≤ D u := fun u => mul_nonneg (mul_nonneg hc hG) (uni_weight_nn u)
  have hh (u : PT) : D u.swap = D u := by
    unfold D uniWeight stripWarmKernel stripEnvelope
    simp only [Prod.fst_swap,Prod.snd_swap,add_comm]
  have hL : ∀ O : B, ‖L O‖ ≤ (∫ u, D u * ‖T O u‖ ∂ν₂) + R O := fun O =>
    uni_dominate (p:=p) uσ ht hG hY h (O:=O.val) O.property
  obtain ⟨K,hK,hb,he⟩ := complex_kernel T hr L
    (fun O => d.uni_report_continuous hi hσ O.val) hc' hn hh hL
  exact ⟨K,hK,hb,fun O ho => he ⟨O,ho⟩⟩

theorem uni_signed_physical {hi : i ≤ endIndex} {e : s.Shot y} {K : PT → ℂ} {E₁ E₂ : ℝ}
    (h : d.UniSignedJump hi e v hσ uσ p a G Y₁ K)
    (hG : 0 ≤ G) (hY : d.UniProvision hi y a δ₀ ξ v Y₁)
    (h₁ : d.EarlierProbeState (y:=y) i hi X v) (h₂ : d.BriefWarmReserve hi X y a δ₀ ξ v E₁)
    (h₃ : d.mildMist hσ uσ y hi X v ≤ E₂)
    (h₄ : Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v))) :
    ‖d.shortJumpEdge e hσ hi X v p - (∫ u, K u * d.briefWarmEntry hσ hi X u v ∂ν₂)‖ ≤
      2*(briefGain q hσ uσ*(G*E₁ + E₂)) := by
  have hh := h.2.2 (d.uniPhysical hi X v) (d.uni_physical (hi:=hi) h₁) h₄
  rw [d.uni_mist_physical,d.uni_read_physical] at hh
  unfold briefWarmEntry
  simp_rw [d.strip_row]
  refine hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (d.uni_provision_physical e hY h₂) hG) h₃)
      (by unfold briefGain;positivity)) (by norm_num))


end Board
end Gauge
end Critical.Shield.Method.Vary
end