import Critical.AlarmFluxTwo

/-! A comparison of the two distorted heat vectors on tapes agreeing
within a radius R. The square root loss in the form error is absorbed
by halving its exponential rate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Decay Collar

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ D H c : ℝ} {ht : 0 < t}
  {x y z : UnitTorus} {j : ℕ}


private theorem ball_cover (hr : 0 < R) (hw : 0 < w) (hx : dist x z ≤ R/(32*Real.pi)) :
    testing (48*(R/w/256*w)) x ⊆ testing (R/4) z := by
  have hp : R/(32*Real.pi) ≤ R/16 :=
    div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith only [Real.two_le_pi])
  intro u hu
  change dist u x ≤ 48*(R/w/256*w) at hu
  rw [show R/w/256*w = R/256 by field_simp; ring] at hu
  change dist u z ≤ R/4
  linarith only [dist_triangle u x z,hx,hp,hu]

def rate (κ γ c : ℝ) := min (min κ γ/256) (c/2)
def slopeCost (δ C κ H : ℝ) := max (tip δ C κ) (Real.sqrt (H/δ)*(2*C/δ))

theorem rate_pos (hk : 0 < κ) (hg : 0 < γ) (hc : 0 < c) : 0 < rate κ γ c := by
  unfold rate
  positivity

theorem slopeCost_nn (hd : 0 < δ) (hC : 0 < C) (κ H : ℝ) :
    0 ≤ slopeCost δ C κ H := by unfold slopeCost tip; positivity

theorem vector_change (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p q : Medium a d (w^2) δ) (hp : p.Localize κ) (hq : q.Localize κ)
    (hH : 0 ≤ H) (hr : 0 < R) (hx : dist x z ≤ R/(32*Real.pi))
    (hf : FormError (ham p) (ham q) (w^2) (H*Real.exp (-(c*(R/w)))) (testing (R/4) z)) :
    ‖vector ht p x - vector ht q x‖ ≤
      3*slopeCost δ C κ H*w⁻¹^2*Real.exp (-(rate κ γ c*(R/w))) := by
  let T := R/w/256
  let E := Real.exp (-(rate κ γ c*(R/w)))
  let F := principal a d w ht x
  let S := testing (48*(T*w)) x
  let V := 2*C/δ*w⁻¹^2
  let U := slopeCost δ C κ H*w⁻¹^4*E
  have hc := b.size
  have hK := slopeCost_nn hd hc κ H
  have hE : 0 < E := Real.exp_pos _
  have hT : 0 ≤ T := by unfold T; positivity
  have he : Real.exp (-(min κ γ*T)) ≤ E := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [show min κ γ*T = min κ γ/256*(R/w) by unfold T; ring]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hu' : 0 ≤ U := by unfold U; positivity
  have hv : 2*w^2*‖F‖/δ ≤ V :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (b.base x)
      (by positivity : 0 ≤ 2*w^2)) hd.le).trans_eq (by unfold V; field_simp; ring)
  have hfit : H*Real.exp (-(c*(R/w)))*V^2 ≤ δ*(w^2*U)^2 := by
    have h₁ : Real.exp (-(c*(R/w))) ≤ E^2 := by
      unfold E
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (show rate κ γ c ≤ c/2 from min_le_right _ _)
        (div_pos hr hw).le]
    have h₂ : Real.sqrt (H/δ)*V*E ≤ w^2*U := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show Real.sqrt (H/δ)*(2*C/δ) ≤ slopeCost δ C κ H
          from le_max_right _ _) (by positivity : 0 ≤ w⁻¹^4)) hE.le) (sq_nonneg w))
      exact le_of_eq (by unfold V; field_simp; ring)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hH) (sq_nonneg V)).trans ?_
    have hV : 0 ≤ V := by unfold V; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) hd.le)
    rw [mul_pow (Real.sqrt (H/δ)*V),mul_pow (Real.sqrt (H/δ)),Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp; ring)
  have hh : 2*‖Decay.weight (shell x w κ (48*(T*w))) F‖^2/δ ≤ δ*U^2 := by
    let M := (Real.exp (1+κ)+1)*(C*w⁻¹^4)*E
    have hM : 0 ≤ M := by unfold M; positivity
    have h₁ : ‖Decay.weight (shell x w κ (48*(T*w))) F‖ ≤ M :=
      (Close.shell_bound hw hu hk hT ((dist_self x).trans_le (mul_nonneg hT hw.le))
        (b.base x) (b.baseClose _ _ hT)).trans (mul_le_mul_of_nonneg_left he (by positivity))
    have h₂ : 2*M/δ ≤ U := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show tip δ C κ ≤ slopeCost δ C κ H from le_max_left _ _)
        (by positivity : 0 ≤ w⁻¹^4)) hE.le)
      exact le_of_eq (by unfold M tip; ring)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (by norm_num : (0:ℝ) ≤ 2)) hd.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) hd.le)
    rw [div_pow, ← mul_div_assoc, sq δ, mul_div_mul_left _ _ hd.ne']
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg M]) hd.le
  have hsmall : FormError (ham p) (ham q) (w^2) (H*Real.exp (-(c*(R/w)))) S :=
    fun u hu => hf u (hu.mono fun _ hz h₀ => hz (fun h₁ => h₀ (ball_cover hr hw hx h₁)))
  exact (stable p.step q.step hd hu' hv (by positivity) hfit (hp x _ F hh) (hq x _ F hh)
    hsmall).trans_eq (by unfold U E; field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

