import Critical.OriginBeamTail
import Critical.TransitArcScalarCoeff
import Critical.TransitArcScalarStrong

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q c : ℝ}
open Ward
open Wick



open Tangent.Origin
variable {E : Set Ω} {A : ℝ}

theorem primary_outside_fifth (hg : 0 < g) (he : MeasurableSet E)
    (hp : (μ).real Eᶜ ≤ Real.exp (-100*A)) {t : ℝ} (ht : 100000 ≤ t) (ha : t^100 ≤ A) :
    SquareBound μ (Eᶜ.indicator (primary φ W i g)) (g/2000/t^5) := by
  have ht' : 0 < t := by linarith only [ht]
  let F := primary φ W i g
  let v := Eᶜ.indicator (fun _ => (1:ℝ))
  have hi : SquareBound μ v (Real.exp (-50*A)) := by
    have hv (z) : ‖v z‖^2 = v z := by
      by_cases hz : z ∈ E <;> simp [v,hz]
    refine ⟨(Real.exp_pos _).le,?_,?_⟩ <;> simp_rw [hv]
    · exact (integrable_const _).indicator he.compl
    unfold v
    rw [integral_indicator he.compl,setIntegral_const,smul_eq_mul,mul_one,← Real.exp_nat_mul]
    exact hp.trans_eq (by congr 1;push_cast;ring)
  have hh : SquareBound μ (fun z => F z ^ 2) (2*g^2) := by
    refine ⟨by positivity,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs,← pow_mul]
    · exact (primary_four φ W i g).1
    change (∫ z, primary φ W i g z ^ 4 ∂μ) ≤ _
    rw [(primary_four φ W i g).2]
    linarith only [sq_nonneg (g^2)]
  have heq (z) : ‖Eᶜ.indicator F z‖^2 = ‖v z‖ * ‖F z ^ 2‖ := by
    by_cases hz : z ∈ E <;> simp [v,hz,Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (F z))]
  refine ⟨by positivity,?_,?_⟩ <;> unfold F at heq
  · simp_rw [heq]
    exact (hi.cross hh).1
  simp_rw [heq]
  have hs : (8000000:ℝ) ≤ t^90 :=
    (by norm_num : (8000000:ℝ) ≤ 100000^2).trans
      ((pow_le_pow_left₀ (by norm_num) ht 2).trans
        (pow_le_pow_right₀ (by linarith only [ht]) (by decide)))
  have hb : Real.exp (-50*A) ≤ 1/(8000000*t^10) := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ t^10)).trans ?_)
    rw [← pow_add]
    change t^100 ≤ _
    linarith only [ha,show 0 ≤ t^100 by positivity,Real.add_one_le_exp (50*A)]
  exact (hi.cross hh).2.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (by ring))

end Critical.Trajectory.FirstContact.Outer
