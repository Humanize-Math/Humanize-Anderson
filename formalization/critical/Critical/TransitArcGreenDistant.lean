import Critical.TransitArcGreenTop
import Critical.TangentThermalCooled
import Critical.JointOffRough
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcDistantDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcDistantVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

open Shot

variable (b : Contact Y β) {t K : ℝ} {P : Op}
local notation "Dom" => UnitTorusDomain


open Alarm.Mass

theorem edge_square {γ : ℝ} (hγ : 0 < γ) (hw : 0 < w) (x y : UnitTorus) :
    Real.exp (-γ*(dist x y/w)) ≤ (Alarm.OffBall.Source.loss (γ/2))^2*(Arc.weight w x y)^2 := by
  have he := edge_polynomial (show 0 < γ/2 by positivity) hw x y
  change Real.exp (-(γ/2)*(dist x y/w)) ≤ Alarm.OffBall.Source.loss (γ/2)*Arc.weight w x y at he
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  rw [←Real.exp_nat_mul,mul_pow,show ((2:ℕ):ℝ)*(-(γ/2)*(dist x y/w)) =
    -γ*(dist x y/w) by push_cast;ring] at hh
  exact hh

theorem distant_mark (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (b : Contact Y β) {G : KineticMatrix} (hG : matrixCube G (1/8)), b.a = matrixHeat G hG →
      Alarm.Thermal.Slender (-b.s) → ∀ (z : Y), Decay.Prepared (b.b.V z) (Real.exp (-b.s)) B →
      ∀ p : PT, let w := Real.exp (-b.s)
      ‖⟪markedSource b p.1,b.G z (markedSource b p.2)⟫_ℂ‖ ≤
        D*(Arc.weight w p.1 p.2)^2/w^6 := by
  obtain ⟨C,γ,hC,hγ,h⟩ := Alarm.Thermal.prepared_profile hd hB
  obtain ⟨U,η,hU,hη,hf⟩ := Alarm.Thermal.blade_price
  let δ := min η γ / 3
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨2*U*C*(Alarm.OffBall.Source.loss (δ/2))^2,by positivity,?_⟩
  intro Y _ b G hG ha hs z hz p w
  let v := b.medium hG z ha (show b.S = Real.exp (-b.s)^2 from rfl)
  have he (x : UnitTorus) : markedSource b x =
      Alarm.Thermal.plain (matrixHeat G hG) (-b.s) x := by
    rw [markedSource,RealAxis.HeatSymbol.screened_apply,←b.corr_eq,ha]
    rfl
  have hw : 0 < w := Real.exp_pos _
  have hs₀ := b.positive
  have h₀ := h hs hG v hz p.2
  have h₁ := hf hs hG (show 0 < b.S/32 by positivity)
    (show b.S/64 ≤ b.S/32 by linarith only [hs₀]) (show b.S/32 ≤ b.S/4 by linarith only [hs₀]) p.1
  have h₂ := h₁.pair h₀ hw le_rfl
  rw [he,he]
  refine h₂.trans ?_
  change 2*(U/(w^2)^2)*(C/w^2)*Real.exp (-δ*(dist p.1 p.2/w)) ≤ _
  refine (mul_le_mul_of_nonneg_left (edge_square hp hw _ _) (by positivity)).trans_eq ?_
  ring

end Critical.Shield.Method.Vary.Gauge.Board.Green
