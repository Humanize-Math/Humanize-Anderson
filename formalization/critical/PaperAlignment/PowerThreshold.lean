import PaperAlignment.PowerConvex
import PaperAlignment.PowerAge
import PaperAlignment.PowerFlags
import PaperAlignment.PowerBudget
import PaperAlignment.PowerPrice
import PaperAlignment.PowerChannels


noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenThresholdFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenThresholdProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
open Moment
variable (eP : ℕ) {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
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

theorem choose_lowEven {ρ : ℝ} (hρ : 0 < ρ) (D P C T : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 2^(order eP)*P^(order eP)*(D*σ)^(eP+2)*C*T ≤ ρ^(eP+2)/2 := by
  have hu : Continuous (fun σ : ℝ => 2^(order eP)*P^(order eP)*(D*σ)^(eP+2)*C*T) := by fun_prop
  have hf := (hu.continuousAt (x := 0)).eventually
    (gt_mem_nhds (show 2^(order eP)*P^(order eP)*(D*(0:ℝ))^(eP+2)*C*T < ρ^(eP+2)/2 by simp; positivity))
  obtain ⟨σ,h₁,h₂,h₃⟩ := ((show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)).and
      (eventually_nhdsWithin_of_eventually_nhds hf))).exists
  exact ⟨σ,h₁,h₂.le,h₃.le⟩

theorem absorb_gateEven {D P₀ T ρ : ℝ} (hm : 1 ≤ M) (hD : 0 < D) (hσ : 0 < σ)
    (h : 2^(order eP)*P₀^(order eP)*(D*σ)^(eP+2)*C*T ≤ ρ^(eP+2)/2) :
    2^(order eP)*(P₀*gate16 M D σ)^(order eP)*C*T ≤ (ρ*(Real.log M/M))^(eP+2)/2 := by
  have hM := zero_lt_one.trans_le hm
  have hlog := Real.log_nonneg hm
  rw [gate16,mul_pow,show (order eP) = 2*(eP+2) from rfl,pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity)]
  calc
    _ = (2^(order eP)*P₀^(order eP)*(D*σ)^(eP+2)*C*T)*(Real.log M/M)^(eP+2) := by
      rw [mul_div_assoc (D*σ),mul_pow (D*σ)];ring
    _ ≤ (ρ^(eP+2)/2)*(Real.log M/M)^(eP+2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_pow ρ];ring

theorem stepEven_small (hb : 0 < β) (hρ : 0 < ρ) :
    ∀ᶠ M : ℝ in atTop, ρ*(Real.log M/M) ≤ startEven eP ∧
      ∀ t : ℝ, t ≤ -β*M → damping eP*(Real.exp t)^2 ≤ ρ*(Real.log M/M) := by
  have hD₀ := damping_pos eP
  have hc : Tendsto (fun M : ℝ => ρ*(Real.log M/M)) atTop (𝓝 0) := by
    simpa using fraction16.const_mul ρ
  filter_upwards [eventually_ge_atTop (1:ℝ),hc.eventually (gt_mem_nhds (startEven_pos eP)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (damping eP/β/ρ))]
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
    _ ≤ damping eP*(1/(β*M)) := by rw [sq];gcongr;exact (mul_le_of_le_one_left (Real.exp_pos _).le hu).trans hx
    _ = damping eP/β/M := by ring
    _ ≤ (ρ*Real.log M)/M := by
      have hh := (div_le_iff₀ hρ).mp hl
      rw [mul_comm]
      gcongr
    _ = _ := mul_div_assoc _ _ _


theorem price_endEven {χ ρ : ℝ} (hχ : 0 < χ) (hρ : 0 < ρ) (hr : ρ ≤ χ/(24*gainCost eP)) :
    ∀ᶠ M : ℝ in atTop, ∀ {D t : ℝ} {n : ℕ},
      0 ≤ D → D ≤ M^(χ/4) → (n:ℝ) ≤ 3*M →
      6 * BoundsEven.initialEven eP D (Real.exp t) * Real.exp ((2*gainCost eP)*n*(ρ*(Real.log M/M))) ≤
        M^χ*(Real.exp t)^4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < χ/2 by positivity)).eventually
      (eventually_ge_atTop (12/startEven eP^(eP+2)))] with M hm hk
  have hp := zero_lt_one.trans_le hm
  have hL := Real.log_nonneg hm
  have hs := startEven_pos eP
  have hg := gainCost_pos eP
  intro D t n hD hD' hn
  have he : Real.exp ((2*gainCost eP)*n*(ρ*(Real.log M/M))) ≤ M^(χ/4) := by
    rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    calc
      _ ≤ (2*gainCost eP)*(3*M)*(χ/(24*gainCost eP)*(Real.log M/M)) := by gcongr
      _ = Real.log M*(χ/4) := by field_simp; ring
  calc
    _ ≤ 6 * BoundsEven.initialEven eP D (Real.exp t) * M^(χ/4) := by
      exact mul_le_mul_of_nonneg_left he (by unfold BoundsEven.initialEven; positivity)
    _ = (12/startEven eP^(eP+2))*D*M^(χ/4)*(Real.exp t)^4 := by unfold BoundsEven.initialEven;ring
    _ ≤ M^(χ/2)*M^(χ/4)*M^(χ/4)*(Real.exp t)^4 := by gcongr
    _ = M^χ*(Real.exp t)^4 := by
      rw [←Real.rpow_add hp,←Real.rpow_add hp,show χ/2+χ/4+χ/4=χ by ring]

end Critical.Shield.Spatial.Quartic


