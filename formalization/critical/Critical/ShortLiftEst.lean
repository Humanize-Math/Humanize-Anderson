import Critical.ShortLiftGrow

/-! A deterministic weighted estimate for the actual lift. Its
constant does not depend on the mass, the radius, or the sample. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Trajectory.FirstContact Decay RealAxis.HeatSymbol
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

variable {δ B : ℝ} (Ω : Type*) [MeasurableSpace Ω]

theorem lift_estimate (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ K₀ c₀ : ℝ, 0 < c₀ ∧ ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ (z : Record.Box) (y : Contact Ω δ) (ω : Ω), y.a = a z → y.S = w^2 →
      Prepared (y.b.V ω) w B → ∀ {K c : ℝ}, K₀ ≤ K → c ≤ c₀ →
      (2*Real.sqrt traceC+1)*WeightedSize w c (y.G ω (liftSource hw z)) ≤ K := by
  obtain ⟨M,γ,hM,hγ,hm⟩ := Decay.MatrixLine.exponential
  obtain ⟨C,hC,hc⟩ := Contact.weighted_row hγ hM
  obtain ⟨κ,hk,hl,_,hg⟩ := Contact.weighted_green (Ω := Ω) hd hB hγ
  let c₀ := 2*κ/3/2
  let K₀ := (2*Real.sqrt traceC+1)*(factor (2*κ/3)*(2/δ*(Real.exp 1*(C*Real.exp κ))))
  refine ⟨K₀,c₀,by unfold c₀; positivity,?_⟩
  intro w hw hu hp z y ω ha ht hv K c hK h₀
  let v := Contact.corrVector z.cube (sq_pos_of_pos hw) 0
  have hh : ∀ᵐ u ∂μ₀, ‖v u‖ ≤ M/w^6*Real.exp (-γ*(dist 0 u/w)) := by
    filter_upwards [Contact.corrVector_ae z.cube (sq_pos_of_pos hw) 0] with u hu'
    unfold v
    rw [hu',Complex.norm_conj]
    exact hm z.cube hw hu hp _ _
  let l := -radial 0 w κ
  have h₁ := hc hw 0 _ hh l κ (Contact.radial_left hw hu hk hl 0)
  have h₂ : ‖Decay.weight l (liftSource hw z)‖ ≤ w^2*Real.exp 1 * (C/w^4*Real.exp κ) := by
    rw [liftSource,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pow_le_one₀ hw.le hu))
      (sq_nonneg _)) h₁ (norm_nonneg _) (by positivity)
  have h₃ := grow (hg hw hu hp z.cube y ω ha ht hv) 0 (liftSource hw z)
  have h₄ : ‖Decay.weight l (y.G ω (liftSource hw z))‖ ≤ 2/δ*(Real.exp 1*(C*Real.exp κ)) := by
    refine h₃.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_)
    field_simp
    ring
  exact le_trans (mul_le_mul_of_nonneg_left ((size_mono hw h₀).trans
    ((grow_size hw hu hk _).trans (mul_le_mul_of_nonneg_left h₄ (factor_nonneg _))))
    (by positivity)) hK

end Probe
end Critical.ShortTest.ShortAt
