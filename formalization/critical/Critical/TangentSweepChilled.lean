import Critical.TangentSlotPulseFree
import Critical.TangentSweepPulse
import Critical.TangentSweepShell
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance sweepChilledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)

variable (l c : ℝ)
open Alarm.Thermal

def sweepChilled (x : UnitTorus) (z : Z) :=
  warmPulse l c x - (a.a.L a.s - b.a.L b.s) (a.G z (warmPulse l c x))

theorem sweepChilled_eq (ha : b.a = a.a) (x : UnitTorus) (z : Z) :
    sweepChilled a b l c x z = Alarm.Thermal.sweepFree a.a (-a.s) l (-b.s) c x (a.G z (warmPulse l c x)) := by
  rw [sweepChilled,←a.corr_eq,←b.corr_eq,ha,Alarm.Thermal.sweepFree]
  rfl

theorem sweepChilled_price {B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (a b : Contact Y δ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      a.a = matrixHeat G hG → b.a = a.a →
      Alarm.Thermal.Slender (-a.s) → ∀ {l c : ℝ}, 0 < c → radiusTime l ≤ a.S →
      4*b.S ≤ radiusTime l → radiusTime l ≤ 2*c → a.S^2 ≤ 2*radiusTime l*c →
      ∀ (z : Y), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
      ∀ x : UnitTorus, Board.LocalLeg (warm_pos b.positive)
        (sweepChilled a b l c x z) x (Real.exp (-a.s)) κ (C/b.S^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Alarm.sweep_shell hd hB
  obtain ⟨C,κ,hC,hκ,hf⟩ := Alarm.Thermal.sweep_free_leg hD.le hγ
  refine ⟨C,κ,hC,hκ,?_⟩
  intro Y _ a b G hG ha hb hs l c hc hl ht hlt ha₀ z hp x
  let p := a.medium hG z ha (show a.S = Real.exp (-a.s)^2 from rfl)
  have hw : Real.exp l ≤ Real.exp (-a.s) := le_of_sq_le_sq hl (Real.exp_pos _).le
  have hc' : Real.exp (-a.s)^4 ≤ 2*(Real.exp l)^2*c := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    exact ha₀
  have h₀ := h (Real.exp_pos _) hs.1 hs.2 (Real.exp_pos _) hw
    (show 0 < radiusTime l/16 by unfold radiusTime; positivity) rfl hG p hp hc hc' x
  have hr : Alarm.Thermal.Profile (a.G z (warmPulse l c x)) x (Real.exp (-a.s)) (D/a.S) γ := by
    rw [show D/a.S = D*(Real.exp (-a.s))⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) x (R*Real.exp (-a.s)) from hu) hu'
  rw [sweepChilled_eq a b l c hb,ha]
  exact hf (s:=-b.s) hs hl ht hG hc hlt hr

theorem returned_sweepChilled (x : UnitTorus) (z : Z) :
    returned a b z (warmPulse l c x) = sweepChilled a b l c x z -
      (a.b.V z - b.b.V z) (a.G z (warmPulse l c x)) := by
  rw [returned,increment,ContinuousLinearMap.add_apply,sweepChilled]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot
