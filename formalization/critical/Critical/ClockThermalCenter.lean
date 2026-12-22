import Critical.ClockThermalIntegrate
import Critical.MeterRegularAllowed

/-! Scale loss is at most eight powers of the observed radius.
The tangent decay from the microscopic end dominates this loss. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)




variable {C D : ℝ}

theorem thermal_scale (hβ : 0 < β) (hN : 300 ≤ N)
    (hB : 100*(C*Shot.thermalPrice β) ≤ N)
    (ha : N ≤ A) (hc : c ≤ 1/100)
    (hd : D ≤ C*Real.exp ((-A/2-(-N/100))/4)) :
    D*Shot.thermalPrice β/(radiusTime (-N/100))^4 + Real.exp (-A) ≤ Real.exp (-(2*c*N))/2 := by
  let R := Shot.thermalPrice β
  have hn : 0 ≤ N := by linarith only [hN]
  have hp : C*R ≤ Real.exp (N/100) := by
    unfold R
    linarith only [Real.add_one_le_exp (N/100),hB]
  have he : D*Shot.thermalPrice β/(radiusTime (-N/100))^4 ≤ Real.exp (-(3*N/100)) := by
    rw [radiusTime,← pow_mul,← Real.exp_nat_mul]
    norm_num
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Shot.thermal_nonneg hβ)) (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm C]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_sub,Real.exp_le_exp]
    linarith only [ha,hn]
  have hm : Real.exp (-A) ≤ Real.exp (-(3*N/100)) :=
    Real.exp_le_exp.mpr (by linarith only [ha,hn])
  have hj : 4*Real.exp (-(3*N/100)) ≤ Real.exp (-(2*c*N)) := by
    refine (mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp (N/100) by
      linarith only [hN,Real.add_one_le_exp (N/100)]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc hn]
  linarith only [he,hm,hj]

theorem center_velocity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ) :
    ∀ᶠ N in atTop, ∀ {A c : ℝ} {w : Input} {a : State} {g : Gauge W φ m B A},
      N ≤ A → c ≤ 1/100 → (∀ᶠ u in 𝓝 w, g.Room u) → ‖direction a‖ ≤ Real.exp (8*A) →
      (∀ (p : g.Shot (-N/100)) (h : g.Room w),
        (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) ∧
        ∃ U D, p.thermalMotion h U ∧ p.Points h (direction a) U D ∧ 0 ≤ D ∧
          D ≤ C*Real.exp ((-A/2-(-N/100))/4)) →
        g.CenterVelocity w a N c := by
  filter_upwards [eventually_ge_atTop (300:ℝ),
    eventually_ge_atTop (100*(C*Shot.thermalPrice β))] with N hn hb
  intro A c w a g ha hc hw hv hs
  refine ⟨hv,?_⟩
  intro p h
  obtain ⟨he,U,D,h₁,h₂,h₃,h₄⟩ := hs p h
  have hd := thermal_scale q.beta hn hb ha hc h₄
  have ht : radiusTime (-N/100) ≤ 1 := pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith only [hn]))
  have hp := p.thermal_physical h hw ht he h₁ h₂ h₃
  exact ⟨fun k hk => (hp.field k hk).trans hd,hp.mixed.trans hd⟩

end Gauge
end Critical.Shield.Method.Vary
