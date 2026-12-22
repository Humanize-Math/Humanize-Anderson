import Critical.TangentStartForward

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchForwardRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchForwardRateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


theorem matched_rates {ℓ : ℝ} (h : Small t g ℓ) (ht : 1024*K ≤ t)
    (ha : |a| ≤ 2*K*(g*ℓ^2)^2) (hb : |b| ≤ (2+K)*(g^2)^2) :
    |a| ≤ g/t^2 ∧ |b/g| ≤ g/t^2 := by
  have hp := zero_lt_one.trans_le h.unit
  have hs := h.positive
  have h₀ : ℓ^4 ≤ t^8 :=
    (pow_le_pow_left₀ (zero_le_one.trans h.lower) h.upper 4).trans_eq (pow_mul t 2 4).symm
  have hk : 2*K ≤ t := by linarith
  have hk' : 2+K ≤ t := by linarith only [h.big,ht]
  constructor
  · refine ha.trans ?_
    calc
      _ = 2*K*(g^2*ℓ^4) := by ring
      _ ≤ t*(g^2*t^8) := mul_le_mul hk (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
        (by positivity) hp.le
      _ = g*(g*t^9) := by ring
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (h.reduce (by decide : 9+2 ≤ 30)) hs.le
  · rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    refine hb.trans ((mul_le_mul_of_nonneg_right hk' (sq_nonneg _)).trans ?_)
    calc
      _ = g^2*(g^2*t^1) := by ring
      _ ≤ g^2*(t^2)⁻¹ := mul_le_mul_of_nonneg_left
        (h.shrink (by decide : 1+2 ≤ 30)) (sq_nonneg _)
      _ = _ := by ring

def blockPrice (R : ℝ) := 2*bill R + lump R + principalBill R

theorem block_price (hr : 0 ≤ R) :
    0 < blockPrice R ∧ 2*bill R+lump R ≤ blockPrice R ∧ lump R ≤ blockPrice R ∧
    bill R ≤ blockPrice R ∧ principalBill R ≤ blockPrice R := by
  have h₁ := bill_pos hr
  have h₂ := lump_pos R
  have h₃ := principalBill_pos hr
  unfold blockPrice
  refine ⟨by positivity,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃]

theorem Flight.move (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ha : |a| ≤ h.data.g/t^2) (hb : |b/h.data.g| ≤ h.data.g/t^2) :
    p.PaidBlock h σ (1,a,b,0) (blockPrice R*(h.data.g/t^2)) := by
  have he : ((1,a,b,0):Velocity MatrixData) = (1,0,0,0)+
      a • ((0,1,0,0):Velocity MatrixData)+(b/h.data.g) • ((0,0,h.data.g,0):Velocity MatrixData) := by
    ext <;> simp [Prod.smul_mk,div_mul_cancel₀ _ h.data.g_positive.ne']
  rw [he]
  refine (((r.clock hw).add ((r.mass hw).scale a)).add ((r.variance hw).scale _)).less ?_
  have hr := zero_le_one.trans r.trial.regular.big
  have h₁ := mul_le_mul_of_nonneg_right ha (lump_pos R).le
  have h₂ := mul_le_mul_of_nonneg_right hb (bill_pos hr).le
  have h₃ := mul_le_mul_of_nonneg_right (block_price hr).2.1 ((abs_nonneg _).trans ha)
  linarith only [h₁,h₂,h₃]
end Shot
end Gauge
end Critical.Shield.Method.Vary
