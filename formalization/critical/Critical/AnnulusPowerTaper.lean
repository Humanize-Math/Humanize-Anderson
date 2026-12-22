import Critical.AnnulusPowerFront

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highTaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




theorem radius16_weight {w s κ : ℝ} (hs : 0 < s) (h : s ≤ w) (hk : 0 ≤ κ) (x y : UnitTorus) :
    screeningDistanceWeight x w κ y ≤ screeningDistanceWeight x s κ y := by
  let d := ∑ j : Fin 4, unitCutoffGauge x 1 y j
  have hd : 0 ≤ d := Finset.sum_nonneg fun j _ => unitCutoffGauge_nonneg x y 1 j
  have hw := hs.trans_le h
  have he : Real.sqrt (w^2+d)/w ≤ Real.sqrt (s^2+d)/s := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      add_div,add_div,div_self (by positivity),div_self (by positivity)]
    gcongr
  change κ / w * (Real.sqrt (w^2+d)/Real.sqrt (1 + Real.sqrt (w^2+d)^2)) ≤
    κ / s * (Real.sqrt (s^2+d)/Real.sqrt (1 + Real.sqrt (s^2+d)^2))
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  conv_lhs => rw [show κ/w * (Real.sqrt (w^2+d)/Real.sqrt (1 + (w^2+d))) =
    κ * (Real.sqrt (w^2+d)/w)/Real.sqrt (1 + (w^2+d)) by ring]
  conv_rhs => rw [show κ/s * (Real.sqrt (s^2+d)/Real.sqrt (1 + (s^2+d))) =
    κ * (Real.sqrt (s^2+d)/s)/Real.sqrt (1 + (s^2+d)) by ring]
  gcongr

theorem cost16_increasing {w s κ : ℝ} (hs : 0 < s) (h : s ≤ w) (hk : 0 ≤ κ) (v : UV) :
    cost16 s κ v ≤ cost16 w κ v := by
  refine sixteen_mono (W_cts w κ v) (fun _ => W_nn _ _ _ _) (fun x => ?_)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (radial x s κ)) v,
    torusMultiplication_coe (unitTorusExponentialWeight (radial x w κ)) v] with y ha hb
  rw [Decay.weight,Decay.weight,ha,hb,norm_mul,norm_mul]
  change ‖(Real.exp (-screeningDistanceWeight x s κ y):ℂ)‖ * ‖v y‖ ≤
    ‖(Real.exp (-screeningDistanceWeight x w κ y):ℂ)‖ * ‖v y‖
  simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (radius16_weight hs h hk x y)))
    (norm_nonneg _)

end Critical.Shield.Spatial.Quartic
