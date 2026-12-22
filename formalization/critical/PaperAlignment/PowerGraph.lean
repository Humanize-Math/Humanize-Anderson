import Critical.AnnulusPowerSolved

/-! A deterministic graph-norm estimate on a physical record. -/
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Powers
theorem cost_zero (u : UV) : cost16 1 0 u = ‖u‖ := by
  have he (x : UnitTorus) : W x 1 0 u = ‖u‖ := by
    refine (sq_eq_sq₀ (W_nn x 1 0 u) (norm_nonneg _)).mp ?_
    have ha (y : UnitTorus) : amp 1 0 x y = 1 := by
      simp [amp,Decay.radial,screeningDistanceWeight]
    rw [W2,←complexL2_integral_norm_sq]
    simp only [ha,one_pow,one_mul]
  refine (pow_left_inj₀ (cost16_nn _ _ _) (norm_nonneg _) (by decide : (16:ℕ) ≠ 0)).mp ?_
  rw [cost16_pow]
  simp only [he,integral_const,Measure.real,torusVolume4]
  norm_num

theorem graph_norm (h : Channel a W₀ j (Real.exp t) M hG) (b : Bare a z K)
    (u : UnitTorusDomain) (hu : ‖u.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z u‖ ≤ C) :
    ‖(matrixHeat G hG).D u‖ ≤ C + (feeFactor q*q.setup.M+K)*(C*Real.exp t^2)/a.τ := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hm := q.setup.nonneg
  have hc := feeFactor_pos q
  have he := full_cost16 h b u 1 0
  simp only [cost_zero] at he
  exact he.trans (add_le_add hv (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity)) ht.le))

theorem near_graph (h : Channel a W₀ j (Real.exp t) M hG) (b : Bare a z K)
    (u : UnitTorusDomain) (hu : ‖u.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z u‖ ≤ C) {T : ℝ} (hT : Real.exp t^2 ≤ T*a.τ) :
    let E := (1+feeFactor q*q.setup.M+K)*C*T
    ‖u.val‖ ≤ Real.exp t^2*E ∧ ‖(matrixHeat G hG).D u‖ ≤ E := by
  intro E
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hm := q.setup.nonneg
  have hc := feeFactor_pos q
  have hC := (norm_nonneg _).trans hv
  have hw : 1 ≤ T := (le_of_mul_le_mul_right ((one_mul _).le.trans
    (h.bottom.trans hT)) ht)
  have he := le_mul_of_one_le_right hC hw
  constructor
  · have hs : C ≤ E := he.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC (by linarith only [hk,mul_nonneg hc.le hm])) (zero_le_one.trans hw))
    exact hu.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
  refine (graph_norm h b u hu hv).trans ((add_le_add he
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hT hC) (by positivity : 0 ≤ feeFactor q*q.setup.M+K)) ht.le)).trans_eq ?_)
  unfold E
  field_simp
  ring

end Powers
end Critical.Shield.Spatial.Quartic
