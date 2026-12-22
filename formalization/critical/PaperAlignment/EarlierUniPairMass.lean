import PaperAlignment.EarlierUniPairSigned
import PaperAlignment.EarlierUniAssemble
import PaperAlignment.EarlierBriefCoupled

/-! An explicit deterministic integrable envelope simultaneously controls the two transport kernels and their normalized difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPairMassUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {b₀ : EarlierDrift} {B₀ : ℝ} {K₀ K₁ K₂ K₃ : PT → ℂ}

def uniDriftEnvelope (g : EarlierDrift) (A r : ℝ) (f : ℕ) (p : PT) :=
  stripEnvelope p r g.κ (((stripPulse g.hκ*g.L)^2 * A^(f*2*7+6))/r^8)

def uniPairWeight (d : Board s w N θ M) (hi : i ≤ endIndex) (y : ℝ) (b₀ a g : EarlierDrift)
    (f : ℕ) (B : ℝ) (p u : PT) :=
  3*uniDriftEnvelope b₀ A (Real.exp y) f p u +
    8*B*(d.uniWeight hi p.2 y a u + d.uniWeight hi p.2 y g u)

def uniWarmMass (a : EarlierDrift) (A : ℝ) (f : ℕ) :=
  stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))*A^(f*2*9+42) *
      (radialCost (show 0 < a.κ/4 from div_pos a.hκ (by norm_num)))^2

def uniPairMass (b₀ a g : EarlierDrift) (B A : ℝ) (f : ℕ) :=
  3*(((stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6))*
    (radialCost (show 0 < b₀.κ/4 from div_pos b₀.hκ (by norm_num)))^2) +
    8*B*(uniWarmMass a A f + uniWarmMass g A f)

theorem uni_pair_mass {hi : i ≤ endIndex} {p : PT}
    (hA : 10 ≤ A) (hB : 0 ≤ B₀) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2)) :
    Integrable (d.uniPairWeight hi y b₀ a g f B₀ p) ν₂ ∧
      (∫ u, d.uniPairWeight hi y b₀ a g f B₀ p u ∂ν₂) ≤ uniPairMass b₀ a g B₀ A f := by
  have ha := s.pos
  have hw (t : EarlierDrift) : Integrable (d.uniWeight hi p.2 y t) ν₂ ∧
      (∫ u, d.uniWeight hi p.2 y t u ∂ν₂) ≤ uniWarmMass t A f := by
    have hm := strip_warm_size_bound t.hκ (by linarith only [hA] : 1 ≤ A) (d.site hi).positive
      (Real.exp_pos (2*t.κ)).le (by positivity : 0 ≤ A^3) le_rfl hr t.L
    have hu := strip_warm_mass t.hκ (d.site hi).positive (Real.exp_pos y)
      (by positivity : 0 < A^3) (Real.exp_pos (2*t.κ)).le (p.2,p.2) t.L A
    exact ⟨hu.1,hu.2.2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩
  let D := (stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6)
  have hd : Integrable (uniDriftEnvelope b₀ A (Real.exp y) f p) ν₂ :=
    strip_envelope_int p (Real.exp y) b₀.κ (D/(Real.exp y)^8)
  have hc : Integrable (fun u => d.uniWeight hi p.2 y a u + d.uniWeight hi p.2 y g u) ν₂ := (hw a).1.add (hw g).1
  refine ⟨(hd.const_mul 3).add (hc.const_mul (8*B₀)),?_⟩
  unfold uniPairWeight
  rw [integral_add (hd.const_mul 3) (hc.const_mul (8*B₀)),integral_const_mul,
    integral_const_mul,integral_add (hw a).1 (hw g).1]
  exact add_le_add (mul_le_mul_of_nonneg_left (strip_mass (show 0 ≤ D by unfold D;positivity)
    (Real.exp_pos y) b₀.hκ p) (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add (hw a).2 (hw g).2) (by positivity))

theorem uni_drift_weight {r V : ℝ} (hA : 0 < A) (hr : 0 < r) (hV : 0 ≤ V)
    (h : StripKernel p r b₀.κ (V*(((stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6))/r^8)) K₀) (u : PT) :
    ‖K₀ u‖ ≤ V*uniDriftEnvelope b₀ A r f p u := by
  have hh := h.far (by positivity) hr b₀.hκ u (m₀:=0)
    (by rw [zero_mul]; exact add_nonneg dist_nonneg dist_nonneg)
  rw [mul_zero,neg_zero,Real.exp_zero,one_mul] at hh
  exact hh.trans_eq (by unfold uniDriftEnvelope stripEnvelope; ring)

theorem uni_pair_weight {hi : i ≤ endIndex} {e : s.Shot y} {U₀ : ℝ}
    (h₁ : StripKernel p (Real.exp y) b₀.κ
      (3*(((stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6))/(Real.exp y)^8)) K₀)
    (h₂ : StripKernel p (Real.exp y) b₀.κ
      (((stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6))/(Real.exp y)^8) K₁)
    (h₃ : StripKernel p (Real.exp y) b₀.κ
      (2*(((stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6))/(Real.exp y)^8)*U₀) (K₀-K₁))
    (h : d.UniTwoKernels hi e z z' hσ a g p E B₀ Y₁ Y₂ K₂ K₃)
    (hU : 0 ≤ U₀) (hE : U₀ ≤ E) (he : E ≤ 1) (hB : 0 ≤ B₀) (u : PT) :
    let W := d.uniPairWeight hi y b₀ a g f B₀ p u
    ‖(K₀-K₂) u‖ ≤ W ∧ ‖(K₁-K₃) u‖ ≤ W ∧ ‖(K₀-K₂) u-(K₁-K₃) u‖ ≤ E*W := by
  intro W
  let r := Real.exp y
  let D := ((stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6))/r^8
  let H := uniDriftEnvelope b₀ A r f p u
  let V := d.uniWeight hi p.2 y a u
  let J := d.uniWeight hi p.2 y g u
  have hA := s.pos
  have hr : 0 < r := Real.exp_pos y
  have h₄ : StripKernel p r b₀.κ (1*D) K₁ := by rw [one_mul]; exact h₂
  have h₅ : StripKernel p r b₀.κ ((2*U₀)*D) (K₀-K₁) := by
    rw [show (2*U₀)*D = 2*D*U₀ by ring];exact h₃
  have h₆ : ‖K₀ u‖ ≤ 3*H := uni_drift_weight (b₀:=b₀) (f:=f) hA hr (by norm_num) h₁ u
  have h₇ : ‖K₁ u‖ ≤ 1*H := uni_drift_weight (b₀:=b₀) (f:=f) hA hr (by norm_num) h₄ u
  have h₈ : ‖K₀ u-K₁ u‖ ≤ 2*U₀*H := uni_drift_weight (b₀:=b₀) (f:=f) hA hr (by positivity) h₅ u
  have hH : 0 ≤ H := by unfold H uniDriftEnvelope stripEnvelope; positivity
  have hV : 0 ≤ V := uni_weight_nn _
  have hJ : 0 ≤ J := uni_weight_nn _
  have hF : 2*(B₀*J)+4*(B₀*E*(V+J)) ≤ 8*B₀*(V+J) := by
    have ht := mul_le_of_le_one_left (by positivity : 0 ≤ B₀*(V+J)) he
    linarith only [ht,mul_nonneg hB hV,mul_nonneg hB hJ]
  obtain ⟨hh,hj,hk⟩ := h.2.2.1 u
  change ‖K₀ u-K₂ u‖ ≤ 3*H+8*B₀*(V+J) ∧ ‖K₁ u-K₃ u‖ ≤ 3*H+8*B₀*(V+J) ∧
      ‖K₀ u-K₂ u-(K₁ u-K₃ u)‖ ≤ E*(3*H+8*B₀*(V+J))
  refine ⟨(norm_sub_le _ _).trans (add_le_add h₆ (hh.trans hF)),
    (norm_sub_le _ _).trans (add_le_add (h₇.trans (by linarith only [hH])) (hj.trans hF)),?_⟩
  rw [show K₀ u-K₂ u-(K₁ u-K₃ u)=K₀ u-K₁ u-(K₂ u-K₃ u) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add h₈ hk).trans ?_)
  change 2*U₀*H + 8*(B₀*E*(V+J)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hE hH,mul_nonneg hU hH]


end Board
end Gauge
end Critical.Shield.Method.Vary
end