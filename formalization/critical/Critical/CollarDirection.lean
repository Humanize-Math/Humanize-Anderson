import Critical.CollarPlateau
import Critical.CollarRadius
import FixedMass.PhysicalInverseLocalGaussianDirection
import FixedMass.PhysicalLocalComparisonGeometry

/-! The displacement multiplier is the response of the actual
mollifier to one localized white-noise coordinate. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ContinuousMap
variable (φ : UnitTorusMollifier) {ε w r : ℝ} (z : UnitTorus)

def ball (z : UnitTorus) (r : ℝ) := Metric.closedBall z (15*r)
theorem measurable_ball (z : UnitTorus) (r : ℝ) : MeasurableSet (ball z r) :=
  Metric.isClosed_closedBall.measurableSet

def direction (z : UnitTorus) (r w : ℝ) :=
  localCubeGaussianDirection w (ball z r) (measurable_ball z r)

theorem direction_norm :
    ‖direction z r w‖^2 = w⁻¹^4*(volume : Measure UnitTorus).real (ball z r) :=
  norm_sq_localCubeGaussianDirection _ _ _

structure Response (φ : UnitTorusMollifier) (hε : 0 < ε) (z : UnitTorus) (r w : ℝ) where
  d : C(UnitTorus,ℝ)
  interval : ∀ x, d x ∈ Set.Icc (0:ℝ) 1
  top : ∀ x, dist x z ≤ 14*r → d x = 1
  outer : ∀ x, 16*r < dist x z → d x = 0
  profile : ∀ x, φ.coordinateProfile hε (direction z r w) x = ((w⁻¹^2*d x:ℝ):ℂ)

theorem response (hε : 0 < ε) (hs : ε*φ.radius ≤ r) (w : ℝ) :
    Nonempty (Response φ hε z r w) := by
  obtain ⟨κ,hκ,hp,hm⟩ := φ.exists_periodizedKernel hε
  let B := ball z r
  have hb : MeasurableSet B := measurable_ball z r
  have he (x y : UnitTorus) (hx : r < dist x y) : κ (x-y) = 0 := by
    rw [hκ]
    apply φ.periodizedDilation_zero_of_far hε
    rw [show dist (x-y) 0 = dist x y by simpa only [sub_self] using dist_sub_right x y y]
    exact hs.trans_lt hx
  refine ⟨⟨unitTorusMollifiedIndicator κ B hb,
    unitTorusMollifiedIndicator_nonneg_le_one κ hp hm B hb,?_,?_,
    φ.coordinateProfile_localCube_eq hε w B hb κ hκ⟩⟩
  · intro x hx
    apply unitTorusMollifiedIndicator_one κ hm B hb
    intro y hy
    have hh := le_of_not_gt (mt (he x y) hy)
    apply Metric.mem_closedBall.mpr
    linarith only [dist_triangle y x z,dist_comm x y,hx,hh]
  · intro x hx
    apply unitTorusMollifiedIndicator_zero
    intro y hy
    apply he
    have hh : dist y z ≤ 15*r := Metric.mem_closedBall.mp hy
    linarith only [dist_triangle x y z,hx,hh]

namespace Response
variable {φ z} {hε : 0 < ε} (d : Response φ hε z r w)

def root : C(UnitTorus,ℂ) :=
  ⟨fun x => (Real.sqrt (d.d x):ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp d.d.continuous)⟩

def P := torusMultiplication d.root

theorem self : d.P.adjoint = d.P := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  exact (torusMultiplication_symmetric d.root (fun _ => Complex.conj_ofReal _) u v).symm

def plateau (hr : 0 < r) (hu : r ≤ 1) {E : Set UnitTorus}
    (he : Metric.closedBall z (16*r) ⊆ E) : Plateau d.P (Profile.radius z r) E where
  m := d.root
  acts u := torusMultiplication_coe _ u
  norm x := by
    change ‖(Real.sqrt (d.d x):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (d.interval x).2
  top x hx := by
    change (Real.sqrt (d.d x):ℂ) = 1
    rw [d.top x (Profile.far_bound z hr hu x hx),Real.sqrt_one,Complex.ofReal_one]
  zero x hx := by
    change (Real.sqrt (d.d x):ℂ) = 0
    rw [d.outer x (lt_of_not_ge (fun h => hx (he (Metric.mem_closedBall.mpr h)))),
      Real.sqrt_zero,Complex.ofReal_zero]

end Response
end Critical.Collar
