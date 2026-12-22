import Critical.TangentThermalPreheat
import Critical.TangentThermalJoint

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
open Method.Vary.Gauge.Board (LocalLeg)
variable {l t : ℝ} {a : RealAxis.HeatSymbol} {ht : 0 < t} {δ : ℝ} {G : KineticMatrix}

theorem leg_sub (h₁ : LocalLeg ht u x r κ C) (h₂ : LocalLeg ht v x r κ D) :
    LocalLeg ht (u-v) x r κ (C+D) := by
  obtain ⟨f,hf,rfl⟩ := h₁
  obtain ⟨g,hg,rfl⟩ := h₂
  exact ⟨f-g,by rw [map_sub]; exact (norm_sub_le _ _).trans (add_le_add hf hg),
    (map_sub _ f g).symm⟩

theorem leg_le (h : LocalLeg ht u x r κ C) (hC : C ≤ D) :
    LocalLeg ht u x r κ D := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.trans hC,he⟩

theorem heat_source :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {l : ℝ}, Slender l →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {κ : ℝ},
      0 < κ → κ ≤ γ → ∀ {t : ℝ} (ht : 0 < t), t ≤ radiusTime l/64 →
      ∀ x : UnitTorus, LocalLeg ht (blade (matrixHeat G hG) l
        (show 0 < radiusTime l/32 by have := pos l; positivity) x) x (Real.exp l) κ
          (factor κ (16*γ)*B/radiusTime l^2) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := blade_price
  refine ⟨C,γ/16,hC.le,by positivity,?_⟩
  intro l hs G hG κ hκ hk t ht h₁ x
  have hp := pos l
  have hd : 0 < radiusTime l/32-t := by linarith
  have hv := h hs hG hd (by linarith) (by linarith) x
  refine ⟨blade (matrixHeat G hG) l hd x,?_,?_⟩
  · rw [show 16*(γ/16)=γ by ring,mul_div_assoc]
    exact hv.weighted (Real.exp_pos _) hs.1 hκ.le (by linarith only [hk,hγ])
  rw [blade_heat _ _ hd ht]
  congr 1
  ring

theorem heat_leg (hη : 0 < η) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {l : ℝ}, Slender l →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {κ : ℝ},
      0 < κ → κ ≤ γ → ∀ {t : ℝ} (ht : 0 < t), t ≤ radiusTime l/16 →
      ∀ {x : UnitTorus} {w C : ℝ} {u : UnitTorusL2}, Real.exp l ≤ w → w ≤ 1 →
      Profile u x w C η →
      LocalLeg ht (Screen.corr (matrixHeat G hG) (radiusTime l) u) x w κ
        (factor κ (16*γ)*(B*w^2*C/radiusTime l^2)) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := back_price hη
  refine ⟨D,γ/16,hD,by positivity,?_⟩
  intro l hs G hG κ hκ hk t ht h₁ x w C u hw hu hv
  have hp := pos l
  have hd : 0 < radiusTime l/8-t := by linarith
  have hb := h hs hG hd (by linarith) hw hv
  refine ⟨torusFourierHeat _ hd.le (boost (matrixHeat G hG) hp u),?_,?_⟩
  · rw [show 16*(γ/16)=γ by ring]
    exact hb.weighted ((Real.exp_pos _).trans_le hw) hu hκ.le (by linarith only [hk,hγ])
  rw [torusFourierHeat_unit_add_apply,← heat_boost _ hp]
  congr 2
  ring

end Critical.Shield.Alarm.Thermal
