import Critical.TangentSlotNearSlide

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


theorem shifted_free (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {l s : ℝ}, Slender l → 4*radiusTime s ≤ radiusTime l →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {x : UnitTorus} {u v : UnitTorusL2}
      {C : ℝ}, Profile (u-v) x (Real.exp l) (C/radiusTime l) η →
      LocalLeg (show 0 < radiusTime s/16 by have := pos s; positivity)
        (free (matrixHeat G hG) l s x u-free (matrixHeat G hG) l s x v)
        x (Real.exp l) κ (B*C/radiusTime s^2) := by
  obtain ⟨A,δ,hA,hδ,ha⟩ := heat_leg hη
  let T := factor δ (16*δ)*A
  have ht : 0 ≤ T := mul_nonneg (factor_pos (by linarith only [hδ])).le hA
  refine ⟨2*T,δ,by positivity,hδ,?_⟩
  intro l s hs hsl G hG x u v L hu
  have hv := pos s
  have hy : radiusTime s ≤ radiusTime l := by linarith only [hsl,hv]
  have hw : Real.exp s ≤ Real.exp l :=
    le_of_sq_le_sq hy (Real.exp_pos _).le
  have hz : Slender s := ⟨hw.trans hs.1,(mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*Real.pi)).trans hs.2⟩
  have hp : 0 < radiusTime s/16 := by positivity
  have hl := pos l
  have hn : 0 ≤ L := by simpa only [zero_mul] using (le_div_iff₀ hl).mp hu.nn
  have hh₁ := ha hs hG hδ le_rfl hp (by linarith only [hy]) le_rfl hs.1 hu
  have hh₂ := ha hz hG hδ le_rfl hp le_rfl hw hs.1 hu
  rw [free,free,sub_sub_sub_cancel_left,←map_sub,ContinuousLinearMap.sub_apply,
    show v-u = -(u-v) by abel,map_neg,map_neg,neg_sub_neg]
  refine leg_le (leg_sub hh₂ hh₁) ?_
  have hi {b : ℝ} : factor δ (16*δ)*(A*Real.exp l^2*(L/radiusTime l)/b^2) = T*L/b^2 := by
    change factor δ (16*δ)*(A*radiusTime l*(L/radiusTime l)/b^2) = _
    rw [show A*radiusTime l*(L/radiusTime l) = A*L by field_simp; ring]
    unfold T
    ring
  rw [hi,hi,mul_assoc 2 T,two_mul (T*L),add_div]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_left (mul_nonneg ht hn) (by positivity) (pow_le_pow_left₀ hv.le hy 2))
end Critical.Shield.Alarm.Thermal
