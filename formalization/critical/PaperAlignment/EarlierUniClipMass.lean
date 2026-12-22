import PaperAlignment.EarlierUniBothPhysical
import PaperAlignment.EarlierUniBareScale

/-! An integrable deterministic envelope for the part of the paired kernels outside the polynomial boundary window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipMassUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {D₀ D₁ D₂ D₃ D₄ J₁ C₁ γ₀ χ : ℝ} {E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "ξ₀" => Room.focusedExponent m

variable {rule : BriefRule q hσ} {P₀ : ℝ} {Y₆ : (ℕ → Ω) → ℝ}
local notation "Duo" => (PT → ℂ) × (PT → ℂ)

variable {D₅ : ℝ} {Λ Λ' Λ'' : Set (ℕ → Ω)}

def uniBox (A r : ℝ) (p : PT) :=
  stripBox p (A^3*(A^3*r)) ∪ stripBox (p.2,p.2) (A^3*(A^3*r))

theorem uni_box_meas (A r : ℝ) (p : PT) : MeasurableSet (uniBox A r p) :=
  (stripBox_meas p _).union (stripBox_meas _ _)

def uniHalfWeight (d : Board s w N θ M) (hi : i ≤ endIndex) (x : UnitTorus) (y : ℝ) (a : EarlierDrift) :=
  let r := Real.exp y
  let D := stripWarmSize a.hκ (d.site hi).S r a.L (Real.exp (2*a.κ)) A (A^3)
  stripEnvelope (x,x) (A^3*r) (a.κ/2) (D/(A^3*r)^8)

def uniHalfEnvelope (g : EarlierDrift) (A r : ℝ) (f : ℕ) (p : PT) :=
  stripEnvelope p r (g.κ/2) (((stripPulse g.hκ*g.L)^2 * A^(f*2*7+6))/r^8)

def uniClipWeight (d : Board s w N θ M) (hi : i ≤ endIndex) (y : ℝ) (b₀ a g : EarlierDrift)
    (f : ℕ) (B : ℝ) (p u : PT) :=
  3*uniHalfEnvelope b₀ A (Real.exp y) f p u +
    8*B*(d.uniHalfWeight hi p.2 y a u + d.uniHalfWeight hi p.2 y g u)

def uniHalfMass (a : EarlierDrift) (A : ℝ) (f : ℕ) :=
  stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))*A^(f*2*9+42) *
      (radialCost (show 0 < a.κ/2/4 from div_pos (half_pos a.hκ) (by norm_num)))^2

def uniClipMass (b₀ a g : EarlierDrift) (B A : ℝ) (f : ℕ) :=
  3*(((stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6))*
    (radialCost (show 0 < b₀.κ/2/4 from div_pos (half_pos b₀.hκ) (by norm_num)))^2) +
    8*B*(uniHalfMass a A f + uniHalfMass g A f)

theorem uni_half_size_nn (d : Board s w N θ M) (hi : i ≤ endIndex) (a : EarlierDrift) (y : ℝ) :
    0 ≤ stripWarmSize a.hκ (d.site hi).S (Real.exp y) a.L (Real.exp (2*a.κ)) A (A^3) := by
  have ha := s.pos
  have hb := (d.site hi).positive
  have hc := strip_warm_factor_nn a.hκ a.L (Real.exp_pos (2*a.κ)).le
  unfold stripWarmSize
  positivity

theorem uni_clip_mass {hi : i ≤ endIndex} {p : PT}
    (hA : 10 ≤ A) (hB : 0 ≤ B₀) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2)) :
    Integrable (d.uniClipWeight hi y b₀ a g f B₀ p) ν₂ ∧
      (∫ u, d.uniClipWeight hi y b₀ a g f B₀ p u ∂ν₂) ≤ uniClipMass b₀ a g B₀ A f := by
  have ha := s.pos
  have hw (t : EarlierDrift) : Integrable (d.uniHalfWeight hi p.2 y t) ν₂ ∧
      (∫ u, d.uniHalfWeight hi p.2 y t u ∂ν₂) ≤ uniHalfMass t A f := by
    have hm := strip_warm_size_bound t.hκ (by linarith only [hA] : 1 ≤ A) (d.site hi).positive
      (Real.exp_pos (2*t.κ)).le (by positivity : 0 ≤ A^3) le_rfl hr t.L
    have hu := strip_mass (d.uni_half_size_nn hi t y) (by positivity : 0 < A^3*Real.exp y)
      (half_pos t.hκ) (p.2,p.2)
    exact ⟨strip_envelope_int _ _ _ _,hu.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩
  let D := (stripPulse b₀.hκ*b₀.L)^2 * A^(f*2*7+6)
  have hd : Integrable (uniHalfEnvelope b₀ A (Real.exp y) f p) ν₂ :=
    strip_envelope_int p (Real.exp y) (b₀.κ/2) (D/(Real.exp y)^8)
  have hc : Integrable (fun u => d.uniHalfWeight hi p.2 y a u + d.uniHalfWeight hi p.2 y g u) ν₂ := (hw a).1.add (hw g).1
  refine ⟨(hd.const_mul 3).add (hc.const_mul (8*B₀)),?_⟩
  unfold uniClipWeight
  rw [integral_add (hd.const_mul 3) (hc.const_mul (8*B₀)),integral_const_mul,
    integral_const_mul,integral_add (hw a).1 (hw g).1]
  exact add_le_add (mul_le_mul_of_nonneg_left (strip_mass (show 0 ≤ D by unfold D;positivity)
    (Real.exp_pos y) (half_pos b₀.hκ) p) (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add (hw a).2 (hw g).2) (by positivity))

theorem uni_half_strip {r : ℝ} {u : PT}
    (hr : 0 < r) (hk : 0 < κ) (hD : 0 ≤ D)
    (hξ : ξ ≤ κ/6*A^3) (hu : A^3*r ≤ dist u.1 p.1 + dist u.2 p.2) :
    stripEnvelope p r κ D u ≤ Real.exp (-ξ)*stripEnvelope p r (κ/2) D u := by
  unfold stripEnvelope
  rw [mul_left_comm _ D,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr hu) hk.le,hξ]

theorem uni_clip_outside {hi : i ≤ endIndex} {u : PT}
    (hA : 10 ≤ A) (hB : 0 ≤ B₀) (h₁ : ξ ≤ b₀.κ/6*A^3)
    (h₂ : ξ ≤ a.κ/6*A^3) (h₃ : ξ ≤ g.κ/6*A^3)
    (hu : u ∉ uniBox A (Real.exp y) p) :
    d.uniPairWeight hi y b₀ a g f B₀ p u ≤ Real.exp (-ξ)*d.uniClipWeight hi y b₀ a g f B₀ p u := by
  have ha := s.pos
  have hr := Real.exp_pos y
  have hu₁ : A^3*Real.exp y ≤ dist u.1 p.1 + dist u.2 p.2 := by
    refine le_trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (n:=3) (by linarith only [hA] : 1 ≤ A))) ?_
    exact (not_le.mp (fun h => hu (.inl h))).le
  have hu₂ : A^3*(A^3*Real.exp y) ≤ dist u.1 p.2 + dist u.2 p.2 :=
    (not_le.mp (fun h => hu (.inr h))).le
  have hw (t : EarlierDrift) (ht : ξ ≤ t.κ/6*A^3) :
      d.uniWeight hi p.2 y t u ≤ Real.exp (-ξ)*d.uniHalfWeight hi p.2 y t u :=
    uni_half_strip (p:=(p.2,p.2)) (u:=u) (by positivity : 0 < A^3*Real.exp y)
      t.hκ (div_nonneg (d.uni_half_size_nn hi t y) (by positivity)) ht hu₂
  unfold uniPairWeight uniClipWeight
  rw [mul_add (Real.exp _),mul_left_comm (Real.exp _) 3,mul_left_comm (Real.exp _) (8*B₀),mul_add (Real.exp _)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (uni_half_strip (p:=p) (u:=u) hr b₀.hκ (by positivity) h₁ hu₁) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add (hw a h₂) (hw g h₃)) (by positivity))


end Board
end Gauge
end Critical.Shield.Method.Vary
end