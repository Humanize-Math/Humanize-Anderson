import Critical.TangentSlotPulseLeg
import Critical.TangentThermalPreleg
noncomputable section
namespace Critical.Shield.Alarm.Thermal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}


open Mass Force
open Method.Vary.Gauge.Board (LocalLeg)

def sweepFree (a : RealAxis.HeatSymbol) (l a₀ s b : ℝ) (x : UnitTorus) (u : UnitTorusL2) :=
  warmPulse a₀ b x - (Screen.corr a (radiusTime l) - Screen.corr a (radiusTime s)) u

theorem sweep_free_leg (hc : 0 ≤ C) (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {l a₀ s : ℝ}, Slender l → radiusTime a₀ ≤ radiusTime l →
    4*radiusTime s ≤ radiusTime a₀ →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {b : ℝ}, 0 < b → radiusTime a₀ ≤ 2*b → ∀ {x : UnitTorus} {u : UnitTorusL2},
    Profile u x (Real.exp l) (C/radiusTime l) η →
      LocalLeg (show 0 < radiusTime s/16 by have := pos s; positivity)
        (sweepFree (matrixHeat G hG) l a₀ s b x u) x (Real.exp l) κ (B/radiusTime s^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := pulse_leg
  obtain ⟨A,δ,hA,hδ,ha⟩ := heat_leg hη
  let k := min (γ/12) δ
  have hk : 0 < k := lt_min (by positivity) hδ
  have h₁ : 12*k ≤ γ := by linarith only [show k ≤ γ/12 from min_le_left _ _]
  have h₂ : k ≤ δ := min_le_right _ _
  let M := Real.exp k * (factor (12*k) (16*γ)*D)
  let T := factor k (16*δ)*A*C
  have hm : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (mul_nonneg (factor_pos
      (by linarith only [hγ,h₁])).le hD)
  have ht : 0 ≤ T := mul_nonneg (mul_nonneg (factor_pos
    (by linarith only [hδ,h₂])).le hA) hc
  refine ⟨M+(T+T),k,by positivity,hk,?_⟩
  intro l a₀ s hs h₀ hsl G hG b hb hd x u hu
  have hv := pos s
  have hy : radiusTime s ≤ radiusTime l := by linarith only [hsl,hv,h₀]
  have hw : Real.exp s ≤ Real.exp l :=
    le_of_sq_le_sq hy (Real.exp_pos _).le
  have hz : Slender s := ⟨hw.trans hs.1,(mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*Real.pi)).trans hs.2⟩
  have hp : 0 < radiusTime s/16 := by positivity
  have hw₀ : Real.exp a₀ ≤ Real.exp l :=
    le_of_sq_le_sq h₀ (Real.exp_pos _).le
  have hz₀ : Slender a₀ := ⟨hw₀.trans hs.1,(mul_le_mul_of_nonneg_left hw₀
    (by positivity : 0 ≤ 2*Real.pi)).trans hs.2⟩
  have hh := (h hz₀ hG (by positivity) h₁ hp (by linarith only [hsl]) hb hd x).enlarge
    (Real.exp_pos _) hw₀ hs.1 (by positivity)
  rw [show 12*k/12 = k by ring, ←mul_div_assoc] at hh
  have hh₁ := ha hs hG hk h₂ hp (by linarith only [hy]) le_rfl hs.1 hu
  have hh₂ := ha hz hG hk h₂ hp le_rfl hw hs.1 hu
  rw [sweepFree,ContinuousLinearMap.sub_apply]
  refine leg_le (leg_sub hh (leg_sub hh₁ hh₂)) ?_
  have hi {b : ℝ} : factor k (16*δ)*(A*Real.exp l^2*(C/radiusTime l)/b^2) = T/b^2 := by
    have := pos l
    change factor k (16*δ)*(A*radiusTime l*(C/radiusTime l)/b^2) = _
    rw [show A*radiusTime l*(C/radiusTime l) = A*C by field_simp; ring]
    unfold T
    ring
  rw [hi,hi,add_div,add_div]
  exact add_le_add (div_le_div_of_nonneg_left hm (by positivity)
    (pow_le_pow_left₀ hv.le (by linarith only [hsl,hv]) 2))
    (add_le_add (div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_left₀ hv.le hy 2)) le_rfl)

end Critical.Shield.Alarm.Thermal
