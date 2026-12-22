import Critical.LoopJetTriangle
import Critical.LoopJetBound
import Critical.LoopAbsolute

/-! Termwise evaluation of the differentiated contraction on the
physical torus at fixed heat time. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

variable {L ℓ t : ℝ}

def jetTerm (m : UnitTorusMollifier) (L : ℝ) (k : Grid 4) (t : ℝ) :=
  (4*Real.pi^2 * (strengthChange m L⁻¹ k * L⁻¹^4)) * (t * Real.exp (-level L k * t))

theorem jetTerm_sum (p : Signs (blend m)) (hL : 0 < L) (ht : 0 < t) :
    HasSum (fun k => jetTerm m L k t) (p.torus L t) := by
  let c := Real.exp (-t/L^2)*((4*Real.pi)^2*t)
  have he (a : UnitTorusMollifier) :
      HasSum (fun k => c * (multiplier L t k * (transform a (periodicFrequency L k)).re))
        (torusWeight a L t) := by
    have ha : HasSum (fun k => multiplier L t k * (transform a (periodicFrequency L k)).re)
        (∫ x, a.φ x * periodHeat4Real L t x) := by
      apply Complex.hasSum_ofReal.mp
      refine (test_series a hL ht).congr_fun fun k => ?_
      rw [Complex.ofReal_mul,real_transform]
    simp_rw [torusWeight,show ∀ x, a.φ x * massive L t x = c * (a.φ x * periodHeat4Real L t x)
      from fun x => by unfold massive period c;ring,integral_const_mul]
    exact ha.mul_left _
  refine (((he p.a).sub (he p.b)).mul_left p.K).congr_fun fun k => ?_
  have hw : strengthChange m L⁻¹ k = 4*(p.K*((transform p.a (periodicFrequency L k)).re -
      (transform p.b (periodicFrequency L k)).re)) := by
    rw [strengthChange,covariance,change,← rescale,flow_blend,transformChange_eq _ p.eq]
    simp [Complex.mul_re]
  unfold jetTerm
  rw [hw]
  unfold level multiplier c
  rw [show -(1/L^2+squareSum (periodicFrequency L k))*t =
    -t/L^2 + -t*squareSum (periodicFrequency L k) by ring,Real.exp_add]
  ring

theorem jet_triangle (p : Signs (blend m)) (hL : 0 < L)
    (ht : 0 < ℓ) (hd : Summable (fun k => |strengthChange m L⁻¹ k|)) :
    HasSum (jet m L⁻¹ ((L⁻¹*ℓ)^2) 1) (triangle (p.torus L) (ℓ^2) / (4*Real.pi^2)) := by
  let D k := (4*Real.pi^2 * (|strengthChange m L⁻¹ k| * L⁻¹^4)) * (2*ℓ^2)
  have ih : Summable D := ((hd.mul_right _).mul_left _).mul_right _
  have hp := sq_pos_of_pos ht
  have hj (k : Grid 4) : IntervalIntegrable (jetTerm m L k) volume 0 (2*ℓ^2) :=
    Continuous.intervalIntegrable (by unfold jetTerm;fun_prop) _ _
  have hn (t : ℝ) (hh : t ∈ Ioc 0 (2*ℓ^2)) (k : Grid 4) : |jetTerm m L k t| ≤ D k := by
    have ht' := hh.1
    rw [jetTerm,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*Real.pi^2),abs_mul,
      abs_of_pos (by positivity : 0 < L⁻¹^4),abs_of_pos (by positivity : 0 < t * Real.exp (-level L k * t))]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right ht'.le ?_).trans hh.2)
      (by positivity)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (level_pos hL _).le) ht'.le)
  have hs := triangle_absolute hp ih hj hn (fun _ hz => jetTerm_sum m p hL hz.1)
  refine (hs.div_const (4*Real.pi^2)).congr_fun fun k => ?_
  rw [jet,← scaled_response hL]
  unfold jetTerm strengthChange
  rw [triangle_scale,heat_triangle (level_pos hL _) hp]
  field_simp [Real.pi_ne_zero]
  ring

end Critical.TwoLoop.Return
