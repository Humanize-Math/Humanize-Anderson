import Critical.OriginMassShift
import Critical.TangentFourthBorn

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary.Gauge.Shot (liftOp)
open TwoLoop.Return

variable {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i : Cutoff} {g c d T : ℝ} {a : Contact Ω δ}

def liftFactor (φ : UnitTorusMollifier) (A B d : ℝ) :=
  16*B*(1+16*d*(1+A)+Real.sqrt (noiseCost φ)*A)

theorem lift_charge (ht : 0 < T) (hu : T ≤ 1) (hs : 0 < R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ d) :
    2^4*(B*R)*(T^2/R+16*(d*T/R)*(1+A*Real.sqrt T) +
      Real.sqrt (noiseCost φ)*A*T/R) ≤ liftFactor φ A B d*T := by
  have hh : Real.sqrt T ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rwa [one_pow]⟩
  have hq : T^2 ≤ T := by nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (add_le_add (div_le_div_of_nonneg_right hq hs.le)
      (mul_le_mul_of_nonneg_left (add_le_add_left
        ((mul_le_mul_of_nonneg_left hh ha).trans_eq (mul_one _)) 1) (by positivity : 0 ≤ 16*(d*T/R)))) _)
      (by positivity)) ?_
  unfold liftFactor
  apply le_of_eq
  field_simp
  ring

theorem Charges.remainder (h : Charges φ W i a E g c w A T) (hw : 0 ≤ w)
    (ht : 0 < T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hm : |c-1| ≤ d*T/a.S) (hs : Steady P E 4 w (B*a.S) a.G) :
    Rows P E 2 4 w (liftFactor φ A B d*T)
      (fun z => liftOp a z - direct φ W i a g z) := by
  have hr : Steady P E 4 w (d*T/a.S) (fun _ => massDrift c) := by
    refine Steady.commuting hw ((abs_nonneg _).trans hm) ?_
      (.of_forall fun _ => (Modulation.drift 0 hw hm).zero)
    intro z l
    rw [massDrift,bracket,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,sub_self]
  have hx := hs.mul (by decide) hw
    (Rows.defect hw h.wave.rows h.sparse hr h.repeated)
  have he (z) :
      a.G z * (a.bare z * (1+direct φ W i a g z) - freeNoise φ W i g z) =
      liftOp a z - direct φ W i a g z := by
    have hh := (frozen_steps a z).2
    rw [mul_sub,mul_one,← mul_assoc] at hh
    unfold liftOp direct
    rw [mul_sub,mul_add,mul_one,mul_add,← mul_assoc,← mul_assoc,
        ← congrArg (fun U => U * freeNoise φ W i g z) hh,sub_mul]
    abel
  simp only [he] at hx
  exact hx.increase hw (lift_charge ht h.unit a.positive ha hb hd)

theorem Charges.lift (h : Charges φ W i a E g c w A T) (hw : 0 ≤ w)
    (ht : 0 < T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hm : |c-1| ≤ d*T/a.S) (hs : Steady P E 4 w (B*a.S) a.G) :
    Rows P E 2 4 w ((liftFactor φ A B d+A)*Real.sqrt T) (liftOp a) := by
  have hr := h.remainder hw ht ha hb hd hm hs
  have hu := hr.add h.wave.rows (by decide)
  simp only [sub_add_cancel] at hu
  refine hu.increase hw ?_
  rw [add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (show T ≤ Real.sqrt T from Real.le_sqrt_of_sq_le (by nlinarith [h.unit]))
    (by unfold liftFactor; positivity)) _


end Critical.Trajectory.FirstContact.Outer.Block

