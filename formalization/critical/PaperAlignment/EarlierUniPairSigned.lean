import PaperAlignment.EarlierSplitAdmissible
import PaperAlignment.EarlierUniPairRead

/-! A common density plus two small corrections, with pointwise control valid for the whole family of admissible derivatives. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPairSignedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

local instance earlierUniPairSignedProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

def UniAct (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (z : ℕ → Ω)
    (hσ : 0 < σ) (p : PT) (B : ℝ) (Y : EP → ℝ) (K : PT → ℂ) :=
  ∀ O, d.UniRule y hi z O → Hermitian (d.uniReport hi hσ O) →
    ‖d.uniRead e i z hσ p O - (∫ u, K u * d.uniReport hi hσ O u ∂ν₂)‖ ≤ 4*(B*Y O)

def UniTwoKernels (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (z z' : ℕ → Ω)
    (hσ : 0 < σ) (a g : EarlierDrift) (p : PT) (E B : ℝ) (Y₁ Y₂ : EP → ℝ) (K K' : PT → ℂ) :=
  let D := fun u => B*d.uniWeight hi p.2 y g u
  let C := fun u => B*E*(d.uniWeight hi p.2 y a u + d.uniWeight hi p.2 y g u)
  Integrable K ν₂ ∧ Integrable K' ν₂ ∧
    (∀ u, ‖K u‖ ≤ 2*D u+4*C u ∧ ‖K' u‖ ≤ 2*D u+4*C u ∧ ‖K u-K' u‖ ≤ 8*C u) ∧
    d.UniAct hi e z hσ p B Y₁ K ∧ d.UniAct hi e z' hσ p B Y₂ K'

theorem uni_weight_continuous (d : Board s w N θ M) (hi : i ≤ endIndex) (x : UnitTorus) (y : ℝ) (a : EarlierDrift) :
    Continuous (d.uniWeight hi x y a) := by
  unfold uniWeight stripWarmKernel stripEnvelope
  fun_prop

theorem uni_weight_swap (d : Board s w N θ M) (hi : i ≤ endIndex) (x : UnitTorus) (y : ℝ) (a : EarlierDrift)
    (u : PT) : d.uniWeight hi x y a u.swap = d.uniWeight hi x y a u := by
  unfold uniWeight stripWarmKernel stripEnvelope
  simp only [Prod.fst_swap,Prod.snd_swap,add_comm]

theorem uni_two_kernels {hi : i ≤ endIndex} {e : s.Shot y} {B₀ : ℝ}
    (hB : 0 ≤ B₀) (hE : 0 ≤ E) (h₁ : Cost Y₁) (h₂ : Cost Y₂)
    (h : d.UniPairReading hi e z z' hσ a g p E B₀ Y₁ Y₂) :
    ∃ K K' : PT → ℂ, d.UniTwoKernels hi e z z' hσ a g p E B₀ Y₁ Y₂ K K' := by
  let D := fun u => B₀*d.uniWeight hi p.2 y g u
  let C := fun u => B₀*E*(d.uniWeight hi p.2 y a u + d.uniWeight hi p.2 y g u)
  let T := d.uniReport hi hσ
  let A₁ := d.uniDomain y hi z
  let A₂ := d.uniDomain y hi z'
  have hc := d.uni_weight_continuous hi p.2 y
  have hD : Continuous D := continuous_const.mul (hc g)
  have hC : Continuous C := continuous_const.mul ((hc a).add (hc g))
  have hd (u : PT) : 0 ≤ D u := mul_nonneg hB (uni_weight_nn u)
  have hf (u : PT) : 0 ≤ C u :=
    mul_nonneg (mul_nonneg hB hE) (add_nonneg (uni_weight_nn u) (uni_weight_nn u))
  have hs (u : PT) : D u.swap = D u := by unfold D; rw [d.uni_weight_swap]
  have hs' (u : PT) : C u.swap = C u := by unfold C; rw [d.uni_weight_swap,d.uni_weight_swap]
  have hL (O O' : EP) (ho : O ∈ A₁) (ho' : O' ∈ A₂) :
      ‖d.uniRead e i z hσ p O - d.uniRead e i z' hσ p O'‖ ≤ obsSize μ₀ D (T (O-O')) +
        ((obsSize μ₀ C (T O) + B₀*Y₁ O) + (obsSize μ₀ C (T O') + B₀*Y₂ O')) := by
    refine (h O O' ho ho').trans_eq ?_
    unfold D C
    rw [obs_mul,obs_mul,obs_mul,obs_add (hc _) (hc _) (d.uni_report_continuous hi hσ O),
      obs_add (hc _) (hc _) (d.uni_report_continuous hi hσ O')]
    let P := d.uniProbe hσ hi p.2 y
    change B₀*(P g (O-O')+(E*(P a O+P g O)+Y₁ O+(E*(P a O'+P g O')+Y₂ O'))) =
      B₀*P g (O-O')+((B₀*E*(P a O+P g O)+B₀*Y₁ O)+(B₀*E*(P a O'+P g O')+B₀*Y₂ O'))
    ring
  exact near_admissible (μ:=μ₀) T A₁ A₂ (h₁.factor hB) (h₂.factor hB)
    (d.uniRead e i z hσ p) (d.uniRead e i z' hσ p) (d.uni_report_continuous hi hσ)
    hD hd hs hC hf hs' hL

theorem UniAct.physical {hi : i ≤ endIndex} {e : s.Shot y} {B₀ Y₀ : ℝ} {M₀ : PT → ℂ}
    (h : d.UniAct hi e v hσ p B₀ Y₁ M₀) (hB : 0 ≤ B₀)
    (h₁ : d.EarlierProbeState (y:=y) i hi X v) (h₂ : Y₁ (d.uniPhysical hi X v) ≤ Y₀)
    (h₃ : Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v))) :
    ‖d.shortJumpEdge e hσ hi X v p - (∫ u, M₀ u*d.briefWarmEntry hσ hi X u v ∂ν₂)‖ ≤
      4*(B₀*Y₀) := by
  have hh := h (d.uniPhysical hi X v) (d.uni_physical (hi:=hi) h₁) h₃
  rw [d.uni_read_physical] at hh
  unfold briefWarmEntry
  simp_rw [d.strip_row]
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hB) (by norm_num))


end Board
end Gauge
end Critical.Shield.Method.Vary
end