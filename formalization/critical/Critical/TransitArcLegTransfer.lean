import Critical.TransitArcLegIdentity

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTransferSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}




open Trajectory.Body
local instance arcLegTransferOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {x : Coordinates.Kinetic}
local notation "I" => Grid 4


theorem difference_exchange {H : Type*} [Ring H] {R T S G X : H}
    (ht : T-R = T*X*R) (hs : S-G = G*X*S) :
    T-S = (1+T*X)*(R-G)*(1+X*S) := by
  have he : (1+T*X)*R = T := by rw [add_mul,one_mul,← ht]; abel
  have hf : G*(1+X*S) = S := by rw [mul_add,mul_one,← mul_assoc,← hs]; abel
  rw [mul_sub,he,sub_mul,mul_assoc (1+T*X) G,hf,mul_add,mul_one,add_mul,one_mul,mul_assoc]
  abel

variable {M M' : ℝ}

theorem Secure.switch_difference (h : Secure d t x M) (g : Secure d t a M') (z : ℕ → Ω) :
    reaction d t a z - switchedGreen h.positive h.small g.small =
    (1+reaction d t a z*(screen t x-screen t a))*
      (reaction d t x z-greenColumn t x h.small)*
      (1+(screen t x-screen t a)*switchedGreen h.positive h.small g.small) :=
  difference_exchange (resolvent_sub (g.solve z).1 (h.solve z).1)
    (switched_resolvent h.positive h.small g.small)

def switchedColumn (d : Modes.Sample (ℕ → Ω)) (ht : 0 < t)
    (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) (z : ℕ → Ω) : Op :=
  (refSum t a 0:ℂ) • (reaction d t a z-switchedGreen ht hx ha)

theorem switched_constant (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) (z : ℕ → Ω) :
    switchedColumn d ht hx ha z e₀ = rawColumn d t a z e₀ := by
  simp only [switchedColumn,smul_sub,ContinuousLinearMap.sub_apply,rawColumn,shapeOp,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,switchedGreen_mode,
    switchedMass_zero,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (refSum_pos ht ha 0).ne',
    Complex.ofReal_one,one_smul]

theorem Secure.switch_column (h : Secure d t x M) (g : Secure d t a M') (z : ℕ → Ω) :
    switchedColumn d h.positive h.small g.small z =
    (1+reaction d t a z*(screen t x-screen t a))*
      centeredColumn d t x h.small z*
      (1+(screen t x-screen t a)*switchedGreen h.positive h.small g.small) := by
  have he : refSum t a 0 = refSum t x 0 := by
    have hh (b : Coordinates.Kinetic) : refSymbol b 0 = 1 := by
      simp [refSymbol,Modes.matrixSymbol,Modes.matrixForm,periodicFrequency,gridPoint]
    rw [refSum,refSum,refShift,refShift,hh a,hh x]
  rw [switchedColumn,centeredColumn,h.switch_difference g,mul_smul_comm,smul_mul_assoc,he]

end Critical.LinearFlow.Meter
