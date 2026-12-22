import PaperAlignment.PowerLensCompact
import PaperAlignment.EarlierStripCutAll
import Critical.TangentSlotPulseLeg
noncomputable section
namespace Critical.Shield.Alarm.Thermal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance briefLegFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance briefLegVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1850000
set_option Elab.async false

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}


open Mass Force
open Method.Vary.Gauge.Board (LocalLeg)

variable {τ : ℝ} (hτ : 0 < τ)

def briefPulse (l b : ℝ) (x : UnitTorus) :=
  ((b⁻¹:ℝ):ℂ) • physicalHeatVector (mul_pos hτ (pos l)) x

include hτ
theorem brief_leg (hτ' : τ ≤ 1/100) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {l : ℝ}, Slender l →
      ∀ {G : KineticMatrix} (_hG : matrixCube G (1/8)) {κ : ℝ},
      0 < κ → κ ≤ γ → ∀ {t : ℝ} (ht : 0 < t), t ≤ τ*radiusTime l/2 →
      ∀ {b : ℝ}, 0 < b → radiusTime l ≤ 2*b →
      ∀ x : UnitTorus, LocalLeg ht (briefPulse hτ l b x) x (Real.exp l) κ
          (factor κ (16*γ)*B/radiusTime l^2) := by
  have ht : DiagonalTail (τ/2) τ := diagonal_tail (by positivity) _
  obtain ⟨C,γ,hC,hγ,h⟩ := ht.sources (half_pos hτ)
  refine ⟨2*C,γ/16,by positivity,by positivity,?_⟩
  intro l hs G hG κ hκ hk t ht h₁ b hb hb' x
  have hp := pos l
  let T := τ*radiusTime l-t
  have hd : 0 < T := by unfold T; linarith
  have ht' : radiusTime l ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hs.1
  have hh : radiusTime l = Real.exp l^2 := rfl
  have ht'' : τ*radiusTime l ≤ 1/100 := (mul_le_of_le_one_right hτ.le ht').trans hτ'
  have hv := h (Real.exp_pos _) hs.1 hs.2 hd (by unfold T;rw [hh] at h₁ ⊢;linarith only [h₁])
    (by unfold T; rw [hh];linarith only [ht]) (by unfold T; linarith only [ht,ht'']) hG
  have hy : Profile (physicalHeatVector hd x) x (Real.exp l) (C*(Real.exp l)⁻¹^2) γ :=
    ⟨hv.heat x,hv.short x⟩
  refine ⟨((b⁻¹:ℝ):ℂ) • physicalHeatVector hd x,?_,?_⟩
  · have hf : 0 < factor κ γ := factor_pos (by linarith only [hk,hγ])
    have hv := hy.weighted (Real.exp_pos _) hs.1 hκ.le (by linarith only [hk,hγ])
    have hb₀ : ‖((b⁻¹:ℝ):ℂ)‖ ≤ 2/radiusTime l := by
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),le_div_iff₀ hp,
        inv_mul_le_iff₀ hb,mul_comm b]
      exact hb'
    rw [map_smul,norm_smul,show 16*(γ/16)=γ by ring]
    exact (mul_le_mul hb₀ hv (norm_nonneg _) (by positivity)).trans_eq (by
      rw [hh]; field_simp; ring)
  rw [map_smul,physicalHeatVector_add ht hd, briefPulse]
  congr 2
  unfold T
  ring

def briefFree (a : RealAxis.HeatSymbol) (l s b : ℝ) (x : UnitTorus) (u : UnitTorusL2) :=
  briefPulse hτ l b x - (Screen.corr a (radiusTime l) - Screen.corr a (radiusTime s)) u

theorem brief_free_leg (hτ' : τ ≤ 1/100) (hc : 0 ≤ C) (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {l s : ℝ}, Slender l → radiusTime s ≤ τ*radiusTime l →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {b : ℝ}, 0 < b → radiusTime l ≤ 2*b → ∀ {x : UnitTorus} {u : UnitTorusL2},
    Profile u x (Real.exp l) (C/radiusTime l) η →
      LocalLeg (show 0 < radiusTime s/16 by have := pos s; positivity)
        (briefFree hτ (matrixHeat G hG) l s b x u) x (Real.exp l) κ (B/radiusTime s^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := brief_leg hτ hτ'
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
  intro l s hs hsl G hG b hb hd x u hu
  have hv := pos s
  have hy : radiusTime s ≤ radiusTime l := hsl.trans (mul_le_of_le_one_left (pos l).le (hτ'.trans (by norm_num)))
  have hw : Real.exp s ≤ Real.exp l :=
    le_of_sq_le_sq hy (Real.exp_pos _).le
  have hz : Slender s := ⟨hw.trans hs.1,(mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*Real.pi)).trans hs.2⟩
  have hp : 0 < radiusTime s/16 := by positivity
  have hh := h hs hG hk h₁ hp (by linarith only [hsl,hv]) hb hd x
  have hh₁ := ha hs hG hk h₂ hp (by linarith only [hy]) le_rfl hs.1 hu
  have hh₂ := ha hz hG hk h₂ hp le_rfl hw hs.1 hu
  rw [briefFree,ContinuousLinearMap.sub_apply]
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

#print axioms brief_free_leg
end Critical.Shield.Alarm.Thermal
end