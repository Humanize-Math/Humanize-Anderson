import Critical.SpatialRestartFourthBalance

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {M d H σ : ℝ}

theorem log_cost (hσ : 0 < σ) (D C : ℝ) :
    ∀ᶠ M : ℝ in atTop, D*Real.log M+C ≤ M^σ := by
  have h := (isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero.const_mul D
  have hc := (tendsto_rpow_neg_atTop hσ).const_mul C
  have hh := h.add hc
  rw [mul_zero,mul_zero,add_zero] at hh
  filter_upwards [eventually_gt_atTop (0:ℝ),hh.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with M hm hi
  change D*(Real.log M/M^σ)+C*M^(-σ) ≤ 1 at hi
  rw [Real.rpow_neg hm.le,←div_eq_mul_inv,←mul_div_assoc,←add_div,div_le_iff₀
    (by positivity),one_mul] at hi
  exact hi

theorem log_depth (hσ : 0 < σ) (hD : 1 ≤ D) (H : ℝ) :
    ∀ᶠ M : ℝ in atTop,
      (⌈D*Real.log M⌉₊:ℝ)+1 ≤ M^σ ∧
      Real.exp (σ/(2*D)*(⌈D*Real.log M⌉₊:ℝ)+H) ≤ M^σ := by
  have hd := zero_lt_one.trans_le hD
  have hl := Real.tendsto_log_atTop.const_mul_atTop (half_pos hσ)
  filter_upwards [eventually_ge_atTop (1:ℝ),log_cost hσ D 2,
    hl.eventually (eventually_ge_atTop (σ/(2*D)+H))] with M hm hh he
  have hm' := zero_lt_one.trans_le hm
  have hn := Real.log_nonneg hm
  have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ D*Real.log M)).le
  refine ⟨by linarith only [hc,hh],?_⟩
  rw [Real.rpow_def_of_pos hm',Real.exp_le_exp]
  have hs := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ σ/(2*D))
  rw [mul_add,mul_one,←mul_assoc, show σ/(2*D)*D=σ/2 by field_simp; ring] at hs
  linarith only [hs,he]

theorem toll_bound (hm : 1 ≤ M) (hu : D ≤ M^σ)
    (hk : (k:ℝ)+1 ≤ M^σ) :
    toll D (M^σ) k ≤ M^(9*σ) := by
  have hp := zero_lt_one.trans_le hm
  have hh : toll D (M^σ) k ≤ M^σ*(M^σ*M^σ)^4 := by
    unfold toll
    gcongr
  refine hh.trans_eq ?_
  rw [←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
  congr 1
  push_cast
  ring

end Critical.Shield.Spatial.Quartic
