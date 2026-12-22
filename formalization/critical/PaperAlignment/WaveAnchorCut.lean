import PaperAlignment.CommonRadial
import PaperAlignment.CommonPowerPairs

/-! Transferring an integrated squared estimate on a collar of width w
to a second difference. The exterior uses exponential locality, so the
cut radius only needs to grow logarithmically in the inverse error. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorCutVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable {γ A T : ℝ}

def collarPrice (C γ A T D : ℝ) :=
  (1 + T^2)*(16*T^4+1)*D + C*(1+(4/(γ/2))^2)*A*Real.exp (-(γ/2)*T)

theorem collar_test (hγ : 0 < γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {w T D C B : ℝ}, 0 < w → 0 < T → 0 < D → 0 ≤ C → 0 ≤ B →
    ∀ {F H : Pair → ℂ} {s : Pair → ℝ},
      Integrable (fun u => F u * H u) ρ → Integrable s ρ →
      (∀ u, ‖H u‖^2 ≤ s u) → (∫ u, s u ∂ρ) ≤ w^4*D^2 →
      (∀ u, ‖H u‖ ≤ C*Real.exp (-γ*(dist u.1 u.2/w))) →
      (∀ u, ‖F u‖ ≤ B*(w^2 + dist u.1 u.2^2)) →
      |(∫ u, F u * H u ∂ρ).re| ≤ B*w^6*collarPrice C γ A T D := by
  obtain ⟨A,hA,h⟩ := exists_unitTorus_integral_exp_distance_le_all_scales
    (half_pos (half_pos hγ))
  refine ⟨A,hA,?_⟩
  intro w T D C B hw hT hD hC hB F H s hi hs hsq hm hl hf
  let X := B*w^2*(1+T^2)
  let Y := B*C*(1+(4/(γ/2))^2)*w^2*Real.exp (-(γ/2)*T)
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  let g (u : Pair) := Real.exp (-(γ/2/2)*(dist u.1 u.2/w))
  have hg : Integrable g ρ := by
    have hc : Continuous g := by unfold g; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg' : (∫ u, g u ∂ρ) ≤ A*w^4 := by
    rw [integral_prod g hg]
    exact (integral_mono hg.integral_prod_left (integrable_const _) (h hw)).trans_eq (by simp)
  obtain ⟨hd,he⟩ := fee_inside (T:=T*w) (U:=X*D) (V:=0) (by positivity)
    (by positivity) le_rfl
  have h₀ (u : Pair) : ‖F u * H u‖ ≤
      sectionFee (T*w) (X*D) 0 u + (X/D)*s u + Y*g u := by
    have hs' := (sq_nonneg _).trans (hsq u)
    rw [norm_mul,sectionFee]
    split
    next ht =>
      have hx : ‖F u‖ ≤ X := (hf u).trans ((mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ dist_nonneg ht.le 2)) hB).trans_eq
        (by unfold X; ring))
      have hh : ‖H u‖ ≤ D + s u / D := by
        rw [←sub_le_iff_le_add',le_div_iff₀ hD]
        nlinarith only [hsq u,sq_nonneg (D-‖H u‖),sq_nonneg D,sq_nonneg ‖H u‖]
      refine (mul_le_mul hx hh (norm_nonneg _) hX).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_right (show 0 ≤ Y*g u by unfold g; positivity))
      exact le_of_eq (by ring)
    next ht =>
      have ht' : T ≤ dist u.1 u.2/w := (le_div_iff₀ hw).mpr (le_of_not_gt ht)
      have hd' := radial_bound (half_pos hγ) hw (dist_nonneg (x:=u.1) (y:=u.2))
      have hu := mul_le_mul hd' (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        ht' (by linarith : -(γ/2) ≤ 0))) (Real.exp_pos _).le (by positivity)
      refine (mul_le_mul (hf u) (hl u) (norm_nonneg _) (by positivity)).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ 0 + X/D*s u by positivity))
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hu
        (mul_nonneg hB hC)).trans_eq ?_)
      · rw [mul_assoc (w^2 + _),←Real.exp_add,show -(γ/2)*(dist u.1 u.2/w)
            + -(γ/2)*(dist u.1 u.2/w) = -γ*(dist u.1 u.2/w) by ring]
        ring
      · unfold Y g; ring
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm ((hd.add (hs.const_mul _)).add (hg.const_mul _)) h₀).trans ?_))
  simp only [Pi.add_apply]
  have hid : Integrable (fun u => sectionFee (T*w) (X*D) 0 u + X/D*s u) ρ :=
    hd.add (hs.const_mul _)
  rw [integral_add hid (hg.const_mul Y),
    integral_add hd (hs.const_mul (X/D)),integral_const_mul,integral_const_mul]
  refine (add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ X/D by positivity))) (mul_le_mul_of_nonneg_left hg' hY)).trans_eq ?_
  unfold X Y collarPrice
  field_simp
  ring

end Critical.Shield.Reset.Comparison
end
