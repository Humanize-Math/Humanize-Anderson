import Critical.SpatialRestartModerateState
import Critical.SpatialRestartModerateSpec
import FixedMass.PhysicalNonlinearPointResmoothing
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moduleRelayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moduleRelayProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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


open scoped ENNReal
local notation "V₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


private theorem integral_physicalHeatProbeMeasure_prod {s : ℝ} (x y : UnitTorus)
    (f : UnitTorus × UnitTorus → ℝ) :
    (∫ p, f p ∂(physicalHeatProbeMeasure s x).prod (physicalHeatProbeMeasure s y)) =
      ∫ p, compactTorusHeat4 1 s (x-p.1)*compactTorusHeat4 1 s (y-p.2)*f p
        ∂(volume : Measure UnitTorus).prod volume := by
  let g (z : UnitTorus) (w : UnitTorus) := compactTorusHeat4 1 s (z-w)
  let F (z : UnitTorus) (w : UnitTorus) := ENNReal.ofReal (g z w)
  have hF (z : UnitTorus) : Measurable (F z) :=
    ((compactTorusHeat4_measurable 1 s).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hNon (z w : UnitTorus) : 0 ≤ g z w := periodHeat4Real_nonneg _ _ _
  have hD : Measurable (fun p : UnitTorus × UnitTorus ↦ F x p.1*F y p.2) :=
    ((hF x).comp measurable_fst).mul ((hF y).comp measurable_snd)
  change (∫ p, f p ∂((volume : Measure UnitTorus).withDensity (F x)).prod
     ((volume : Measure UnitTorus).withDensity (F y))) = _
  rw [prod_withDensity (hF x) (hF y),
    integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun p ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) f]
  simp only [F,g,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hNon _ _),smul_eq_mul]



namespace Moderate

def weight (s κ γ : ℝ) (x u v : UnitTorus) := κ*(dist x u/s)-γ*(dist u v/s)

theorem weight_cont (s κ γ : ℝ) (x : UnitTorus) :
    Continuous (fun p : UnitTorus × UnitTorus => weight s κ γ x p.1 p.2) := by
  unfold weight
  fun_prop

variable (hs : 0 < s) (hk : 0 ≤ κ) (hg : 0 ≤ γ) (hkg : κ+γ ≤ 1) (x : UnitTorus)

include hs hk hg hkg in
theorem weight_diff (u v p q : UnitTorus) :
    weight s κ γ x u v - weight s κ γ x p q ≤ dist p u / s + dist q v / s := by
  have h₁ := dist_triangle x p u
  have h₂ : dist p q ≤ dist p u + dist u v + dist q v := by
    rw [dist_comm q v]
    exact (dist_triangle p v q).trans (add_le_add_right (dist_triangle p u v) _)
  have hγ : γ ≤ 1 := by linarith
  unfold weight
  field_simp
  apply div_le_div_of_nonneg_right _ hs.le
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hk,mul_le_mul_of_nonneg_left h₂ hg,
    mul_le_mul_of_nonneg_right hkg (dist_nonneg : 0 ≤ dist p u),
    mul_le_mul_of_nonneg_right hγ (dist_nonneg : 0 ≤ dist q v)]

theorem heat_density :
    ∃ B : ℝ, 0 < B ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ p y : UnitTorus,
      compactTorusHeat4 1 (s^2/16) (p-y) ≤ B/s^4*Real.exp (-(dist p y / s)) := by
  obtain ⟨B,hB,hb⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨1+256*B*Real.exp 1,by positivity,?_⟩
  intro s hs hu p y
  have ht : s^2/16 ≤ 1 := by
    have := pow_le_one₀ hs.le hu (n := 2)
    linarith
  refine (hb (by positivity) ht (p-y)).trans ?_
  rw [dist_zero_right,← dist_eq_norm]
  have he : Real.exp (-(dist p y^2) / (8*(s^2/16))) ≤
      Real.exp 1*Real.exp (-(dist p y/s)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    rw [show -(dist p y^2) / (8*(s^2/16)) = -2*(dist p y/s)^2 by field_simp; ring]
    linarith only [sq_nonneg (dist p y/s),sq_nonneg (1-dist p y/s)]
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ B * (s^2/16)⁻¹ ^ 2)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) (Real.exp_pos _).le))
  change B * (s^2 / 16)⁻¹ ^ 2 * _ =
    256*B*Real.exp 1/s^4 * _
  field_simp
  ring

def density (s κ γ : ℝ) (x : UnitTorus) {τ : ℝ} (ht : 0 < τ) (T : UnitTorusOperator)
    (p : UnitTorus × UnitTorus) :=
  Real.exp (-weight s κ γ x p.1 p.2) * (s^6*‖physicalHeatSmoothedKernel ht T p‖)

theorem density_cont (s κ γ : ℝ) (x : UnitTorus) {τ : ℝ} (ht : 0 < τ) (T : UnitTorusOperator) :
    Continuous (density s κ γ x ht T) :=
  (Real.continuous_exp.comp (weight_cont s κ γ x).neg).mul
    (continuous_const.mul (continuous_physicalHeatSmoothedKernel ht T).norm)

include hs hk hg hkg in
theorem probe (hB : 0 < B)
    (h : ∀ p y : UnitTorus, compactTorusHeat4 1 (s^2/16) (p-y) ≤ B/s^4*Real.exp (-(dist p y / s)))
    {τ : ℝ} (ht : 0 < τ) (he : τ = s^2/16) (T : UnitTorusOperator) (p q : UnitTorus) :
    s^6*‖physicalHeatSmoothedKernel (add_pos ht ht) T (p,q)‖ ≤
      B^2/s^8*(∫ u, density s κ γ x ht T u ∂V₂)*Real.exp (weight s κ γ x p q) := by
  subst τ
  let R (u : UnitTorus × UnitTorus) := compactTorusHeat4 1 (s^2/16) (p-u.1) *
    compactTorusHeat4 1 (s^2/16) (q-u.2) * ‖physicalHeatSmoothedKernel ht T u‖
  have hc : Continuous R :=
    (((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_fst)).mul
      ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_snd))).mul
       (continuous_physicalHeatSmoothedKernel ht T).norm
  have hi := hc.integrable_of_hasCompactSupport (μ:=V₂) (HasCompactSupport.of_compactSpace _)
  have hj := (density_cont s κ γ x ht T).integrable_of_hasCompactSupport
    (μ:=V₂) (HasCompactSupport.of_compactSpace _)
  rw [physicalHeatSmoothedKernel_integral_probeMeasure ht ht]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity : 0 ≤ s^6)).trans ?_
  rw [integral_physicalHeatProbeMeasure_prod,← integral_const_mul,← integral_const_mul,
    ← integral_mul_const]
  refine integral_mono (hi.const_mul _) ((hj.const_mul _).mul_const _) ?_
  rintro ⟨u,v⟩
  dsimp only [R,density]
  have he := mul_le_mul (h p u) (h q v) (periodHeat4Real_nonneg _ _ _) (by positivity)
  have he' : Real.exp (-(dist p u / s)) * Real.exp (-(dist q v / s)) ≤
      Real.exp (-weight s κ γ x u v) * Real.exp (weight s κ γ x p q) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [weight_diff hs hk hg hkg x u v p q]
  have hh : compactTorusHeat4 1 (s^2/16) (p-u) * compactTorusHeat4 1 (s^2/16) (q-v) ≤
      B^2/s^8 * (Real.exp (-weight s κ γ x u v) * Real.exp (weight s κ γ x p q)) := by
    refine he.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ B^2/s^8)))
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    (by positivity : 0 ≤ s^6)).trans_eq ?_
  ring

include hs hk hg hkg in
theorem raw (hB : 0 < B)
    (h : ∀ p y : UnitTorus, compactTorusHeat4 1 (s^2/16) (p-y) ≤ B/s^4*Real.exp (-(dist p y / s)))
    {τ : ℝ} (ht : 0 < τ) (he : τ = s^2/16) {y : Contact Z β}
    (hy : y.a = matrixHeat G hG) (hS : y.S = s^2) (z : Z)
    (p q : UnitTorus) :
    s^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (p,q)‖ ≤
      B^2/s^8*(∫ u, density s κ γ x ht (y.field z) u ∂V₂)*Stay.Source.Moderate.gain^64*
        Real.exp (weight s κ γ x p q) := by
  have hn : 0 ≤ ∫ u, density s κ γ x ht (y.field z) u ∂V₂ :=
    integral_nonneg fun _ => by unfold density; positivity
  refine y.weighted_kernel hG hy hs hS (ω:=weight s κ γ x) ?_ ?_ ?_ ?_ (by positivity) z ?_ p q
  rotate_left 4
  · intro u v
    rw [physicalHeatSmoothedKernel_congr_time y.eighth (add_pos ht ht) (by rw [hS,he]; ring)]
    exact probe hs hk hg hkg x hB h ht he _ _ _
  · intro u v w
    simpa only [dist_self,zero_div,zero_add,dist_comm w v] using
      weight_diff hs hk hg hkg x u v u w
  · intro v u w
    simpa only [dist_self,zero_div,add_zero,dist_comm w u] using
      weight_diff hs hk hg hkg x u v w v
  · intro u
    unfold weight
    fun_prop
  · intro v
    unfold weight
    fun_prop

end Moderate
end Critical.Shield.Spatial.Quartic
