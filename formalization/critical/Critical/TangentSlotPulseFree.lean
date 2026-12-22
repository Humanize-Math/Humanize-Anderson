import Critical.TangentSlotPulseLeg
import Critical.AnnulusPointBudget
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotChilledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)

def normalPulse (x : UnitTorus) :=
  ((a.base⁻¹:ℝ):ℂ) • physicalHeatVector (warm_pos a.positive) x

def chilled (x : UnitTorus) (z : Z) :=
  normalPulse a x - (a.a.L a.s - b.a.L b.s) (a.G z (normalPulse a x))

theorem chilled_eq (ha : b.a = a.a) (x : UnitTorus) (z : Z) :
    chilled a b x z = Alarm.Thermal.pulseFree a.a (-a.s) (-b.s) a.base x (a.G z (normalPulse a x)) := by
  have he : normalPulse a x = Alarm.Thermal.warmPulse (-a.s) a.base x := rfl
  rw [chilled,←a.corr_eq,←b.corr_eq,ha,Alarm.Thermal.pulseFree,← he]
  rfl

theorem chilled_price {B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (a b : Contact Y δ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      a.a = matrixHeat G hG → b.a = a.a →
      Alarm.Thermal.Slender (-a.s) → 4*b.S ≤ a.S →
      ∀ (z : Y), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
      ∀ x : UnitTorus, Board.LocalLeg (warm_pos b.positive)
        (chilled a b x z) x (Real.exp (-a.s)) κ (C/b.S^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Alarm.warm_shell hd hB
  obtain ⟨C,κ,hC,hκ,hf⟩ := Alarm.Thermal.pulse_free_leg hD.le hγ
  refine ⟨C,κ,hC,hκ,?_⟩
  intro Y _ a b G hG ha hb hs ht z hp x
  let p := a.medium hG z ha (show a.S = Real.exp (-a.s)^2 from rfl)
  have hu : a.S ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hs.1
  have ht' := Tangent.Reading.base_lower a hu
  have h₀ := h (Real.exp_pos _) hs.1 hs.2 (warm_pos a.positive) rfl hG p hp a.base_pos ht' x
  have hr : Alarm.Thermal.Profile (a.G z (normalPulse a x)) x (Real.exp (-a.s)) (D/a.S) γ := by
    rw [show D/a.S = D*(Real.exp (-a.s))⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) x (R*Real.exp (-a.s)) from hu) hu'
  rw [chilled_eq a b hb,ha]
  exact hf (s:=-b.s) hs ht hG a.base_pos ht' hr

theorem returned_chilled (x : UnitTorus) (z : Z) :
    returned a b z (normalPulse a x) = chilled a b x z -
      (a.b.V z - b.b.V z) (a.G z (normalPulse a x)) := by
  rw [returned,increment,ContinuousLinearMap.add_apply,chilled]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot
