import Critical.TangentThermalFront
import Critical.TransitPointReplay
import Critical.TangentStartTape

/-! The free part of restart uses only the difference of the two
reference heat corrections. It has a genuine localized preimage. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalCooledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)

def cooled (x : UnitTorus) (z : Z) :=
  markedSource a x - (a.a.L a.s - b.a.L b.s) (a.G z (markedSource a x))

theorem cooled_eq (ha : b.a = a.a) (x : UnitTorus) (z : Z) :
    cooled a b x z = Alarm.Thermal.free a.a (-a.s) (-b.s) x (a.G z (markedSource a x)) := by
  have he : markedSource a x = Alarm.Thermal.plain a.a (-a.s) x := by
    rw [markedSource,RealAxis.HeatSymbol.screened_apply,←a.corr_eq]
    rfl
  rw [cooled,←a.corr_eq,←b.corr_eq,ha,Alarm.Thermal.free,← he]
  rfl

theorem cooled_price {B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (a b : Contact Y δ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      a.a = matrixHeat G hG → b.a = a.a →
      Alarm.Thermal.Slender (-a.s) → 4*b.S ≤ a.S →
      ∀ (z : Y), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
      ∀ x : UnitTorus, Board.LocalLeg (warm_pos b.positive)
        (cooled a b x z) x (Real.exp (-a.s)) κ (C/b.S^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Alarm.Thermal.prepared_profile hd hB
  obtain ⟨C,κ,hC,hκ,hf⟩ := Alarm.Thermal.free_leg hD.le hγ
  refine ⟨C,κ,hC,hκ,?_⟩
  intro Y _ a b G hG ha hb hs ht z hp x
  let p := a.medium hG z ha (show a.S = Real.exp (-a.s)^2 from rfl)
  have he : markedSource a x = Alarm.Thermal.plain (matrixHeat G hG) (-a.s) x := by
    rw [markedSource,RealAxis.HeatSymbol.screened_apply,←a.corr_eq,ha]
    rfl
  have h₀ := h hs hG p hp x
  rw [cooled_eq a b hb,he,ha]
  exact hf (s:=-b.s) hs ht hG h₀

theorem returned_cooled (x : UnitTorus) (z : Z) :
    returned a b z (markedSource a x) = cooled a b x z -
      (a.b.V z - b.b.V z) (a.G z (markedSource a x)) := by
  rw [returned,increment,ContinuousLinearMap.add_apply,cooled]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot
