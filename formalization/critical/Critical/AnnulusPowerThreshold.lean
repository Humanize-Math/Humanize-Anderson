import Critical.AnnulusPowerRemainder

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moderatePriceThresholdFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderatePriceThresholdProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep

theorem fraction16 :
    Tendsto (fun M : ℝ => Real.log M/M) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using
    (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero

theorem gate16_range {D : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    ∀ᶠ M : ℝ in atTop, 0 < gate16 M D σ ∧ gate16 M D σ ≤ 1 := by
  have hc : Tendsto (fun M : ℝ => D*σ*(Real.log M/M)) atTop (𝓝 0) := by
    simpa using fraction16.const_mul (D*σ)
  filter_upwards [eventually_gt_atTop (1:ℝ),hc.eventually (gt_mem_nhds zero_lt_one)]
    with M hm hx
  have hM := zero_lt_one.trans hm
  have hL := Real.log_pos hm
  rw [gate16]
  exact ⟨by positivity,Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow,mul_div_assoc]; exact hx.le⟩⟩

theorem choose_low16 {ρ : ℝ} (hρ : 0 < ρ) (D P C T : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 65536*P^16*(D*σ)^8*C*T ≤ ρ^8/2 := by
  have hu : Continuous (fun σ : ℝ => 65536*P^16*(D*σ)^8*C*T) := by fun_prop
  have hf := (hu.continuousAt (x := 0)).eventually
    (gt_mem_nhds (show 65536*P^16*(D*(0:ℝ))^8*C*T < ρ^8/2 by simp; positivity))
  obtain ⟨σ,h₁,h₂,h₃⟩ := ((show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)).and
      (eventually_nhdsWithin_of_eventually_nhds hf))).exists
  exact ⟨σ,h₁,h₂.le,h₃.le⟩

theorem absorb_gate16 {D P₀ T ρ : ℝ} (hm : 1 ≤ M) (hD : 0 < D) (hσ : 0 < σ)
    (h : 65536*P₀^16*(D*σ)^8*C*T ≤ ρ^8/2) :
    65536*(P₀*gate16 M D σ)^16*C*T ≤ (ρ*(Real.log M/M))^8/2 := by
  have hM := zero_lt_one.trans_le hm
  have hlog := Real.log_nonneg hm
  rw [gate16,mul_pow,show 16 = 2*8 by decide,pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity)]
  calc
    _ = (65536*P₀^16*(D*σ)^8*C*T)*(Real.log M/M)^8 := by ring
    _ ≤ (ρ^8/2)*(Real.log M/M)^8 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem step16_small (hb : 0 < β) (hρ : 0 < ρ) :
    ∀ᶠ M : ℝ in atTop, ρ*(Real.log M/M) ≤ start16 ∧
      ∀ t : ℝ, t ≤ -β*M → 12*(Real.exp t)^2 ≤ ρ*(Real.log M/M) := by
  have hc : Tendsto (fun M : ℝ => ρ*(Real.log M/M)) atTop (𝓝 0) := by
    simpa using fraction16.const_mul ρ
  filter_upwards [eventually_ge_atTop (1:ℝ),hc.eventually (gt_mem_nhds start16_pos),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (12/β/ρ))]
    with M hm he hl
  have hM := zero_lt_one.trans_le hm
  refine ⟨he.le,fun t ht => ?_⟩
  have hx : Real.exp t ≤ 1/(β*M) := by
    refine (Real.exp_le_exp.mpr ht).trans ?_
    rw [neg_mul,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [Real.add_one_le_exp (β*M)])
  have hu : Real.exp t ≤ 1 :=
    Real.exp_le_one_iff.mpr (ht.trans (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
  calc
    _ ≤ 12*(1/(β*M)) := by rw [sq];gcongr;exact (mul_le_of_le_one_left (Real.exp_pos _).le hu).trans hx
    _ = 12/β/M := by ring
    _ ≤ (ρ*Real.log M)/M := by
      have hh := (div_le_iff₀ hρ).mp hl
      rw [mul_comm]
      gcongr
    _ = _ := mul_div_assoc _ _ _

end Critical.Shield.Spatial.Quartic
