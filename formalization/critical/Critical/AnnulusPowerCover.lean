import Critical.AnnulusPowerIntegrate

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}

theorem jacket_bound16 (hs : 0 < s) (ha : 0 ≤ a)
    (hB : 0 < B) (hb : ∀ x, (∫ y, window a x y) ≤ B*s^4) (κ : ℝ) (u : UV) :
    sixteen (jacket s κ a u) ≤ (1+B/tax κ) * cost16 s κ u := by
  have hh := cost16_nn s κ u
  have ht := tax_pos κ
  refine le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
    ((jacket_sixteen hs ha hB hb κ u).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity : 0 ≤ B / tax κ)
    (le_add_of_nonneg_left zero_le_one) 8).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide))) (by positivity)

theorem jackets16 (o : Optic Z β) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s t : ℝ} {i : ℕ}, stepRadius t i ≤ s →
      ∀ κ u, sixteen (jacket s κ (slope o t i) u) ≤ (1+B/tax κ)*cost16 s κ u := by
  obtain ⟨B,hB,hb⟩ := window_mass o.hi
  refine ⟨B,hB,?_⟩
  intro s t i hs κ u
  have hp := step_pos t i
  have hpos := hp.trans_le hs
  have ha := (slope_pos o t i).le
  refine jacket_bound16 hpos ha hB (fun x => ?_) κ u
  have hc : Continuous (window (slope o t i) x) := by unfold window; fun_prop
  have hc' : Continuous (window (o.ξ/(6*s)) x) := by unfold window; fun_prop
  refine (integral_mono (ci hc) (ci hc') fun y => ?_).trans (hb hpos x)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
    (div_le_div_of_nonneg_left o.hi.le (by positivity) (mul_le_mul_of_nonneg_left hs (by norm_num))))
    dist_nonneg)

end Critical.Shield.Spatial.Quartic
