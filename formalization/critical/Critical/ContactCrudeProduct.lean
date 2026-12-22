import Critical.ContactCrudeFour
import FixedMass.CumulantCrudeGeometry

/-! The first of the eight endpoints is fixed. Each of the other
seven integrations contributes exactly the same radial mass. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory Trajectory.FirstContact.Contact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}
  {w b C A : ℝ} {d : UnitTorus → ℝ}
local notation "ν" => endpointVolume
local notation "ρ" => (endpointVolume.prod endpointVolume)

def edgeWeight (d : UnitTorus → ℝ) (p : Edge) := d p.1*d p.2
def doubleWeight (d : UnitTorus → ℝ) (p : Two) := edgeWeight d p.1*edgeWeight d p.2
def weight7 (d : UnitTorus → ℝ) (x : UnitTorus) (p : Edge) (r : Two) :=
  d x*edgeWeight d p*doubleWeight d r

theorem weight7_cost (hd : Integrable d)
    (hb : ∀ x p r, ‖truncated Q F (((0,x),p),r)‖ ≤ A*weight7 d x p r) :
    connectedPrice Q F ≤ A*(∫ u, d u)^7 := by
  let m := ∫ u, d u
  have he : Integrable (edgeWeight d) ν := hd.mul_prod hd
  have hr : Integrable (doubleWeight d) ρ := he.mul_prod he
  have he' : (∫ p, edgeWeight d p ∂ν) = m^2 := by
    rw [sq]; exact integral_prod_mul d d
  have hr' : (∫ r, doubleWeight d r ∂ρ) = m^4 := by
    change (∫ r : Two, edgeWeight d r.1 * edgeWeight d r.2 ∂ρ) = _
    rw [integral_prod_mul (edgeWeight d) (edgeWeight d),he']; ring
  have h₁ (x : UnitTorus) (p : Edge) :
      (∫ r, ‖truncated Q F (((0,x),p),r)‖ ∂ρ) ≤ A*d x*m^4*edgeWeight d p := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (hr.const_mul (A*d x*edgeWeight d p)) (.of_forall fun r =>
        (hb x p r).trans_eq (by unfold weight7; ring))).trans_eq ?_
    rw [integral_const_mul,hr']; ring
  have h₂ (x : UnitTorus) :
      (∫ p, ∫ r, ‖truncated Q F (((0,x),p),r)‖ ∂ρ ∂ν) ≤ A*m^6*d x := by
    refine (integral_mono_of_nonneg (.of_forall fun _ =>
      integral_nonneg (fun _ => norm_nonneg _)) (he.const_mul (A*d x*m^4))
        (.of_forall (h₁ x))).trans_eq ?_
    rw [integral_const_mul,he']; ring
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ =>
    integral_nonneg (fun _ => norm_nonneg _)) (hd.const_mul (A*m^6))
      (.of_forall h₂)).trans_eq ?_
  rw [integral_const_mul]; unfold m; ring

def radialProfile (b w : ℝ) (x : UnitTorus) :=
  Real.exp (-(b*(dist x 0/w)))

theorem radial_nonneg (b w : ℝ) (x p r) : 0 ≤ weight7 (radialProfile b w) x p r := by
  unfold weight7 doubleWeight edgeWeight radialProfile
  positivity

theorem radial_cost (hw : 0 < w) (hA : 0 ≤ A)
    (hc : (∫ u, radialProfile b w u) ≤ C*w^4)
    (hb : ∀ x p r, w^16 * ‖truncated Q F (((0,x),p),r)‖ ≤
      A*weight7 (radialProfile b w) x p r) :
    connectedPrice Q F ≤ A*C^7*(w^2)^6 := by
  have hd : Continuous (radialProfile b w) := by unfold radialProfile; fun_prop
  have hi := hd.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have he : 0 ≤ ∫ u, radialProfile b w u := integral_nonneg fun _ => (Real.exp_pos _).le
  refine (weight7_cost (Q := Q) (F := F) (A := A/w^16) hi ?_).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hc 7) (by positivity)).trans_eq ?_)
  · intro x p r
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact hb x p r
  · field_simp
    ring

end Critical.Stay.Source.EndpointKernel
