import Critical.TangentThermalBlade

/-! Localized testing of the inverse correction at a smaller heat time. -/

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
open Method.Vary.Gauge.Shot.Backheat

def Slender (l : ℝ) : Prop := Real.exp l ≤ 1 ∧ 2*Real.pi*Real.exp l ≤ 1

theorem blade_price :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧
    ∀ {l : ℝ}, Slender l → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {t : ℝ} (ht : 0 < t), radiusTime l/64 ≤ t → t ≤ radiusTime l/4 →
      ∀ x : UnitTorus, Profile (blade (matrixHeat G hG) l ht x) x (Real.exp l)
        (B/(radiusTime l)^2) γ := by
  obtain ⟨B,γ,hB,hγ,h⟩ := diagonal_tail (show (0:ℝ) < 1/64 by norm_num) (1/4)
  refine ⟨B,γ,hB,hγ,?_⟩
  intro l hs G hG t ht h₁ h₂ x
  have hh : radiusTime l = (Real.exp l)^2 := rfl
  have hl := pow_le_one₀ (Real.exp_pos l).le hs.1 (n:=2)
  have he := h (Real.exp_pos l) hs.1 hs.2 ht (by linarith only [hh,h₁])
    (by linarith only [hh,h₂]) (by linarith only [hh,h₂,hl]) hG x
  have hid : blade (matrixHeat G hG) l ht x =
      diagonal (matrixHeat G hG) (matrixKinetic G hG) (Real.exp l^2)
        (physicalHeatDomain ht x) := by
    rw [diagonal,matrixKinetic_eq_heat]
    rfl
  rw [hid,show B/radiusTime l^2 = B*(Real.exp l)⁻¹^4 by rw [hh,div_eq_mul_inv,inv_pow,← pow_mul]]
  exact ⟨he.1,he.2⟩

theorem gaussian_price :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
    ∀ {l : ℝ}, Slender l → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (x : UnitTorus), Profile (T l (Force.residual (matrixHeat G hG) l (Force.H l x)))
        x (Real.exp l) B γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := OffBall.Gaussian.kernel_bound
  obtain ⟨B,hB,hb⟩ := by_point hγ
  refine ⟨B*C,γ/2,by positivity,by positivity,?_⟩
  intro l hs G hG x
  rw [show B*C = B*Real.exp l^2*(C/(Real.exp l)^2) by field_simp; ring]
  refine hb (Real.exp_pos l) (by positivity) x _ ?_
  filter_upwards [h_ae l (Force.residual (matrixHeat G hG) l (Force.H l x))] with y hy
  rw [hy,dist_comm x y]
  exact h hG l hs.1 hs.2 y x

theorem ray_price :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
    ∀ {l : ℝ}, Slender l → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {t : ℝ} (ht : 0 < t), radiusTime l/64 ≤ t → t ≤ radiusTime l/4 →
      ∀ x : UnitTorus,
      Profile (ray (matrixHeat G hG) l (blade (matrixHeat G hG) l ht x))
        x (Real.exp l) (B/radiusTime l) γ := by
  obtain ⟨A,η,hA,hη,h⟩ := gaussian_price
  obtain ⟨C,γ,hC,hγ,hc⟩ := blade_price
  obtain ⟨B,hB,hb⟩ := by_point (show 0 < min η γ / 3 by positivity)
  refine ⟨B*(2*A*C),min η γ/3/2,by positivity,by positivity,?_⟩
  intro l hs G hG t ht h₁ h₂ x
  have hp := pos l
  rw [show B*(2*A*C)/radiusTime l = B*Real.exp l^2*(2*A*(C/(radiusTime l)^2)) by
    change _ = B*radiusTime l*_
    field_simp; ring]
  refine hb (Real.exp_pos l) (by positivity) x _ ?_
  filter_upwards [ray_entry (matrixHeat G hG) l ht x] with y hy
  rw [hy,dist_comm x y]
  exact (h hs hG y).pair (hc hs hG ht h₁ h₂ x) (Real.exp_pos l) le_rfl

theorem back_price (hη : 0 < η) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
    ∀ {l : ℝ}, Slender l → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {t : ℝ} (ht : 0 < t), t ≤ radiusTime l/8 →
      ∀ {x : UnitTorus} {w C : ℝ} {u : UnitTorusL2}, Real.exp l ≤ w →
      Profile u x w C η →
      Profile (torusFourierHeat t ht.le (boost (matrixHeat G hG) (pos l) u))
        x w (B*w^2*C/(radiusTime l)^2) γ := by
  obtain ⟨D,γ,hD,hγ,h⟩ := ray_price
  obtain ⟨B,hB,hb⟩ := by_point (show 0 < min γ η / 3 by positivity)
  refine ⟨B*D,min γ η/3/2,by positivity,by positivity,?_⟩
  intro l hs G hG t ht hu x w C u hw hv
  have hp := pos l
  have hc := hv.nn
  have hw' := (Real.exp_pos l).trans_le hw
  rw [show B*D*w^2*C/radiusTime l^2 = B*w^2*(D*C/(radiusTime l)^2) by ring]
  refine hb hw' (by positivity) x _ ?_
  filter_upwards [ray_test (matrixHeat G hG) l ht u] with y hy
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two hp)
  rw [hy,dist_comm x y]
  have hc := h hs hG (add_pos (eighth l) ht) (by linarith only [ht,hp]) (by linarith only [hu]) y
  exact (hc.pair hv hw' hw).trans_eq (by field_simp; ring)

end Critical.Shield.Alarm.Thermal
