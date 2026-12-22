import PaperAlignment.EarlierUniFar

/-! Hahn-Banach selection with an extra exponential dependence on endpoint separation, at the same physical error budget. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniFarSignedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance earlierUniFarSignedProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

def uniFarFactor (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (y : ℝ) (p : PT) :=
  if Real.exp y ≤ dist p.1 p.2 then min 1 (3*Real.exp (-(lensDecay q hσ uσ*(dist p.1 p.2/Real.exp y/10)))) else 1

theorem uni_far_factor (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (y : ℝ) (p : PT) :
    0 ≤ uniFarFactor q hσ uσ y p ∧ uniFarFactor q hσ uσ y p ≤ 1 := by
  unfold uniFarFactor
  split
  · exact ⟨by positivity,min_le_left _ _⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem uni_far_dominate {hi : i ≤ endIndex} {e : s.Shot y} (uσ : σ ≤ 1/100)
    (ht : Alarm.Thermal.Slender y) (hG : 0 ≤ G) (hY : Cost Y₁)
    (h : d.UniAllPrefixes hi v hσ p.2 y a G Y₁)
    (ho : d.UniRule y hi v O) :
    let c := briefGain q hσ uσ
    let V := uniFarFactor q hσ uσ y p
    ‖d.uniRead e i v hσ p O‖ ≤
      (∫ u, V*c*G*d.uniWeight hi p.2 y a u * ‖d.uniReport hi hσ O u‖ ∂ν₂) +
      c*(G*Y₁ O + d.uniMist e i v hσ uσ O) := by
  intro c V
  by_cases hv : V = 1
  · rw [hv,one_mul]
    exact uni_dominate uσ ht hG hY h ho
  have hd : Real.exp y ≤ dist p.1 p.2 := by
    by_contra hc
    exact hv (if_neg hc)
  let E := Real.exp (-(lensDecay q hσ uσ*(dist p.1 p.2/Real.exp y/10)))
  have he : V = 3*E := by
    unfold V uniFarFactor at hv ⊢
    rw [if_pos hd] at hv ⊢
    exact min_eq_right (le_of_not_ge (fun hh => hv (min_eq_left hh)))
  let Z := d.uniProbe hσ hi p.2 y a O
  let D := d.uniMist e i v hσ uσ O
  have hZ : 0 ≤ Z := uni_probe_nn
  have hT := hY.nonneg O
  have hu : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i v O) (G*(Z+Y₁ O)/(d.point e).S) := by
    have hh := (h O ho).scale (-1)
    rw [neg_one_smul,norm_neg,norm_one,one_mul] at hh
    rw [d.point_time,mul_div_assoc]
    exact hh
  have hh := uni_far_read (hσ:=hσ) (p:=p) (Y:=G*(Z+Y₁ O)) uσ ht (by positivity) hd le_rfl hu
  have hi' : (∫ u, V*c*G*d.uniWeight hi p.2 y a u * ‖d.uniReport hi hσ O u‖ ∂ν₂) = V*c*G*Z := by
    rw [show Z = ∫ u, d.uniWeight hi p.2 y a u * ‖d.uniReport hi hσ O u‖ ∂ν₂ from rfl,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    ring
  rw [hi']
  refine hh.trans ?_
  change c * (3*E*(G*(Z+Y₁ O))+D) ≤ V*c*G*Z + c*(G*Y₁ O + D)
  rw [←he]
  have hc : 0 ≤ c := by unfold c briefGain; positivity
  have h₀' := mul_le_of_le_one_left (by positivity : 0 ≤ c*G*Y₁ O) (uni_far_factor q hσ uσ y p).2
  change V*(c*G*Y₁ O) ≤ _ at h₀'
  linarith only [h₀']

theorem uni_far_jump {hi : i ≤ endIndex} {e : s.Shot y} (uσ : σ ≤ 1/100)
    (ht : Alarm.Thermal.Slender y) (hG : 0 ≤ G) (hY : Cost Y₁)
    (h : d.UniAllPrefixes hi v hσ p.2 y a G Y₁) :
    ∃ K : PT → ℂ, d.UniSignedJump hi e v hσ uσ p a G Y₁ K ∧
      ∀ u, ‖K u‖ ≤ uniFarFactor q hσ uσ y p * (2*(briefGain q hσ uσ*G*d.uniWeight hi p.2 y a u)) := by
  let V := uniFarFactor q hσ uσ y p
  have hV : 0 ≤ V := (uni_far_factor q hσ uσ y p).1
  let C := briefGain q hσ uσ
  let B := d.uniDomain y hi v
  let T := (d.uniReport hi hσ).comp B.subtype
  let L := (d.uniRead e i v hσ p).comp B.subtype
  let D := fun u => V*C*G*d.uniWeight hi p.2 y a u
  let R := fun O : B => C*(G*Y₁ O.val + d.uniMist e i v hσ uσ O.val)
  have hc : 0 ≤ C := by unfold C briefGain;positivity
  have hr : Cost R :=
    (((hY.factor hG).sum (d.uni_mist_cost e i v hσ uσ)).factor hc).compose B.subtype
  have hc' : Continuous D := by
    unfold D uniWeight stripWarmKernel stripEnvelope
    fun_prop
  have hn : ∀ u, 0 ≤ D u := fun u => mul_nonneg (mul_nonneg (mul_nonneg hV hc) hG) (uni_weight_nn u)
  have hh (u : PT) : D u.swap = D u := by
    unfold D uniWeight stripWarmKernel stripEnvelope
    simp only [Prod.fst_swap,Prod.snd_swap,add_comm]
  have hL : ∀ O : B, ‖L O‖ ≤ (∫ u, D u * ‖T O u‖ ∂ν₂) + R O := fun O =>
    uni_far_dominate (p:=p) uσ ht hG hY h (O:=O.val) O.property
  obtain ⟨K,hK,hb,he⟩ := complex_kernel T hr L
    (fun O => d.uni_report_continuous hi hσ O.val) hc' hn hh hL
  have h' (u : PT) : ‖K u‖ ≤ V*(2*(C*G*d.uniWeight hi p.2 y a u)) :=
    (hb u).trans_eq (by unfold D; ring)
  refine ⟨K,⟨hK,?_,fun O ho => he ⟨O,ho⟩⟩,h'⟩
  intro u
  have hu : 0 ≤ d.uniWeight hi p.2 y a u := uni_weight_nn _
  exact (h' u).trans (mul_le_of_le_one_left (by positivity) (uni_far_factor q hσ uσ y p).2)


end Board
end Gauge
end Critical.Shield.Method.Vary
end