import PaperAlignment.EarlierUniPairChain
import PaperAlignment.EarlierUniEdges

/-! The full jump difference is controlled by one input difference plus two exponentially damped input costs and the physical remainders. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPairReadUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {V : Input}

def UniPairReading (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (z z' : ℕ → Ω)
    (hσ : 0 < σ) (a g : EarlierDrift) (p : PT) (E B : ℝ) (Y₁ Y₂ : EP → ℝ) :=
  ∀ O O', d.UniRule y hi z O → d.UniRule y hi z' O' →
    ‖d.uniRead e i z hσ p O - d.uniRead e i z' hσ p O'‖ ≤
      B * d.uniPairValue hσ hi p.2 y a g O O' (Y₁ O) (Y₂ O') E

theorem uni_pair_read {hi : i ≤ endIndex} {e : s.Shot y}
    (hG : 1 ≤ G) (hR : 0 ≤ R) (hS : R ≤ A^2*Real.exp y)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hE : 0 < E) (he : E ≤ 1)
    (hδ : Real.exp (-(lensDecay q hσ uσ*(R/Real.exp y/10))) ≤ E)
    (hγ : Real.exp (-(γ/2*(U/Real.exp y))) ≤ E) (hd : dist p.1 p.2 ≤ U/240)
    (hn : d.MildNearInputs e hσ V p.1 U (D*Real.exp (-(γ*(U/Real.exp y)))) z z')
    (h : d.UniPairPrefixes hi e z z' hσ uσ a g p.2 R E G K Y₁ Y₂) :
    d.UniPairReading hi e z z' hσ a g p E (focusJumpChange (lensRawC q hσ uσ) D K*(G*3)) Y₁ Y₂ := by
  intro O O' ho ho'
  let T := d.uniPairValue hσ hi p.2 y a g O O' (Y₁ O) (Y₂ O') E
  let Y := G*(3*(T/E))
  let Z := G*(3*((T/E)/(Real.exp y)^2))
  obtain ⟨hT,h₁,h₂,h₃,h₄,h₅⟩ := h O O' ho ho'
  have ht : 0 ≤ T := hT
  have hg := zero_le_one.trans hG
  have hY : 0 ≤ Y := by unfold Y;positivity
  have hZ : Z = Y/(d.point e).S := by unfold Z Y;rw [d.point_time];ring
  have hTE : T ≤ Y*E := by
    unfold Y
    rw [mul_assoc,mul_assoc,div_mul_cancel₀ _ hE.ne']
    exact (le_mul_of_one_le_left ht (by norm_num : (1:ℝ) ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) hG)
  have hc {v : ℕ → Ω} {Q : EP}
      (hv : EarlierOn p.2 (A^2*Real.exp y) (d.uniPrefix i v Q (obs)) Z) :
      EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i v Q) (Y/(d.point e).S) := by
    have hh := hv.scale (-1)
    rw [neg_one_smul,norm_neg,norm_one,one_mul,hZ] at hh
    exact hh
  have hd' : EarlierOn p.2 R (d.uniJump e i z' O' - d.uniJump e i z O) (K*(Y/(d.point e).S*E)) := by
    have hh := h₅.scale (-1)
    rw [neg_one_smul,norm_neg,norm_one,one_mul,neg_sub] at hh
    change EarlierOn p.2 R (-d.uniPrefix i z' O' (obs) - -d.uniPrefix i z O (obs)) _
    rw [←hZ,neg_sub_neg]
    exact hh
  refine (uni_edge_local hσ uσ hY hR hS hD hK hE.le he hδ hγ hd hn
    ⟨hc h₃,h₁.trans hTE⟩ ⟨hc h₄,h₂.trans hTE⟩ hd').trans_eq ?_
  change _ = _ * T
  unfold Y
  field_simp
  <;> ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end