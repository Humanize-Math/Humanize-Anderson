import Critical.TangentThermalLegs

/-! The restart without the ordinary activation terms is controlled by
heat preimages centered at the two original tested points. -/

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

def plain (a : RealAxis.HeatSymbol) (l : ℝ) (x : UnitTorus) :=
  blade a l (show 0 < radiusTime l/32 by have := pos l; positivity) x

def free (a : RealAxis.HeatSymbol) (l s : ℝ) (x : UnitTorus) (u : UnitTorusL2) :=
  plain a l x - (Screen.corr a (radiusTime l) - Screen.corr a (radiusTime s)) u

theorem prepared_profile {β B : ℝ} (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {l : ℝ}, Slender l →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (Real.exp l^2) β),
      Prepared p.U (Real.exp l) B → ∀ x : UnitTorus,
      Profile (p.step.R (plain (matrixHeat G hG) l x))
        x (Real.exp l) (C/radiusTime l) γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := marked_shell hd hB
  refine ⟨C,γ,hC,hγ,?_⟩
  intro l hs G hG p hp x
  have ht : 0 < radiusTime l/32 := by have := pos l; positivity
  have hh := h (Real.exp_pos l) hs.1 hs.2 ht rfl hG p hp x
  have he : plain (matrixHeat G hG) l x =
      principal (matrixHeat G hG) (matrixKinetic G hG) (Real.exp l) ht x := by
    rw [principal,diagonal,matrixKinetic_eq_heat]
    rfl
  rw [he,show C/radiusTime l = C*(Real.exp l)⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
  refine ⟨hh.2.1,?_⟩
  intro R hR
  obtain ⟨u,hu,hu'⟩ := hh.2.2 R hR
  exact close_of_inside (show Inside (u : UnitTorusL2) x (R*Real.exp l) from hu) hu'

theorem free_leg (hc : 0 ≤ C) (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {l s : ℝ}, Slender l → 4*radiusTime s ≤ radiusTime l →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {x : UnitTorus} {u : UnitTorusL2},
    Profile u x (Real.exp l) (C/radiusTime l) η →
      LocalLeg (show 0 < radiusTime s/16 by have := pos s; positivity)
        (free (matrixHeat G hG) l s x u) x (Real.exp l) κ (B/radiusTime s^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := heat_source
  obtain ⟨A,δ,hA,hδ,ha⟩ := heat_leg hη
  let k := min γ δ
  have hk : 0 < k := lt_min hγ hδ
  have h₁ : k ≤ γ := min_le_left _ _
  have h₂ : k ≤ δ := min_le_right _ _
  let M := factor k (16*γ)*D
  let T := factor k (16*δ)*A*C
  have hm : 0 ≤ M := mul_nonneg (factor_pos (by linarith only [hγ,h₁])).le hD
  have ht : 0 ≤ T := mul_nonneg (mul_nonneg (factor_pos
    (by linarith only [hδ,h₂])).le hA) hc
  refine ⟨M+(T+T),k,by positivity,hk,?_⟩
  intro l s hs hsl G hG x u hu
  have hv := pos s
  have hy : radiusTime s ≤ radiusTime l := by linarith only [hsl,hv]
  have hw : Real.exp s ≤ Real.exp l :=
    le_of_sq_le_sq hy (Real.exp_pos _).le
  have hz : Slender s := ⟨hw.trans hs.1,(mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*Real.pi)).trans hs.2⟩
  have hp : 0 < radiusTime s/16 := by positivity
  have hh := h hs hG hk h₁ hp (by linarith only [hsl]) x
  have hh₁ := ha hs hG hk h₂ hp (by linarith only [hy]) le_rfl hs.1 hu
  have hh₂ := ha hz hG hk h₂ hp le_rfl hw hs.1 hu
  rw [free,ContinuousLinearMap.sub_apply]
  refine leg_le (leg_sub hh (leg_sub hh₁ hh₂)) ?_
  have hi {b : ℝ} : factor k (16*δ)*(A*Real.exp l^2*(C/radiusTime l)/b^2) = T/b^2 := by
    have := pos l
    change factor k (16*δ)*(A*radiusTime l*(C/radiusTime l)/b^2) = _
    rw [show A*radiusTime l*(C/radiusTime l) = A*C by field_simp; ring]
    unfold T
    ring
  rw [hi,hi,add_div,add_div]
  exact add_le_add (div_le_div_of_nonneg_left hm (by positivity) (pow_le_pow_left₀ hv.le hy 2))
    (add_le_add (div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_left₀ hv.le hy 2)) le_rfl)

end Critical.Shield.Alarm.Thermal
