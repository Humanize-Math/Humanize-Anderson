import Critical.CollarCoordinate
import Critical.CollarAveraged

/-! On the affine line the masks are frozen. Only the bare potential
changes. This identifies the analytic jump with the one used for
the rank estimate, even when the line and anchor use different
probability spaces. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
namespace Response
variable {φ : UnitTorusMollifier} {ε r w : ℝ} {z : UnitTorus}
  {hε : 0 < ε} (d : Response φ hε z r w) {Z Y : Type}
  [MeasurableSpace Z] [MeasurableSpace Y]
  (b : Sample Z) (ω : Z) (c : Sample Y) (v : Y) (g x : ℝ)

def Line (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (z : UnitTorus) (r w : ℝ)
    (b : Sample Z) (ω : Z) (c : Sample Y) (v : Y) (g x : ℝ) : Prop :=
  c.ref.D = b.ref.D ∧ c.V v = b.V ω -
    torusScaledNoiseOperator (g:ℂ) ((x:ℂ) • φ.coordinateProfile hε (direction z r w))

include d

theorem affine (h : Line φ hε z r w b ω c v g x) :
    pencil b ω d.P (g/w^2) 1 x = c.A v - Complex.I • UnitTorusDomain.subtype := by
  refine LinearMap.ext fun u => ?_
  rw [d.equation,base,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,Complex.ofReal_one,mul_one,b.apply,c.apply,h.1,h.2,
    ContinuousLinearMap.sub_apply]
  abel

theorem resolvent (h : Line φ hε z r w b ω c v g x) (hg : 0 < g) (hw : 0 < w) :
    LocalAverage.inverse b ω d.P (g/w^2) 1 x = c.damped v := by
  have ha := (LocalAverage.spec b ω d.P (div_pos hg (sq_pos_of_pos hw)) zero_lt_one
    (Complex.ofReal_im x).ge).1
  rw [d.affine b ω c v g x h] at ha
  have hc := c.damped_spec v
  refine ContinuousLinearMap.ext fun f => ?_
  have hi := ha.inverse_apply ⟨_,hc.inDomain f⟩
  rwa [hc.apply_inverse] at hi

end Response
end Critical.Collar
