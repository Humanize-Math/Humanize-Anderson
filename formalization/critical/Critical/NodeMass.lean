import Critical.ExtraLift
import Critical.CollarPlateau

/-! Local forcing bound in physical units. Here v² = 2t/d².
The operator W used inside the weight is dimensionless. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open ExtraLift TraceOverlap
variable {d v : ℝ} {E : Set UnitTorus} {W : UnitTorusOperator}

def size (E : Set UnitTorus) (f : UnitTorusL2) (W R : UnitTorusOperator) (d v : ℝ) :=
  d^2*Real.sqrt (localSq E f W R v)

theorem basic (h : ∀ u, ‖P u‖^2 ≤ mass E u) (f : UnitTorusL2)
    (W R : UnitTorusOperator) (v : ℝ) :
    ‖P (R f)‖ ≤ Real.sqrt (localSq E f W R v) ∧
    v^2*‖P f‖ ≤ Real.sqrt (localSq E f W R v) ∧
    v^2*‖P (W (R f))‖ ≤ Real.sqrt (localSq E f W R v) := by
  have hn (u) := (sq_nonneg _).trans (h u)
  have he (u) : (v^2*‖P u‖)^2 ≤ v^4*mass E u := by
    rw [mul_pow,show (v^2)^2 = v^4 by ring]
    exact mul_le_mul_of_nonneg_left (h u) (by positivity : 0 ≤ v^4)
  unfold localSq
  refine ⟨Real.le_sqrt_of_sq_le ((h _).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (add_nonneg (hn _) (hn _))))),?_,?_⟩
  · exact Real.le_sqrt_of_sq_le ((he _).trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hn _)) (by positivity)).trans (le_add_of_nonneg_left (hn _))))
  · exact Real.le_sqrt_of_sq_le ((he _).trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (hn _)) (by positivity)).trans (le_add_of_nonneg_left (hn _))))

theorem physical (h : ∀ u, ‖P u‖^2 ≤ mass E u) (ht : 0 < t)
    (hv : d^2*v^2 = 2*t) (u : UnitTorusL2)
    (hu : u = ((d^2:ℝ):ℂ) • R f) :
    ‖P u‖ ≤ size E f W R d v ∧ t*‖P (f-W (R f))‖ ≤ size E f W R d v := by
  obtain ⟨ha,hb,hc⟩ := basic h f W R v
  constructor
  · rw [hu,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  · rw [map_sub]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hb hc) (sq_nonneg d)
    rw [← mul_add,← mul_assoc,hv] at h₁
    unfold size
    linarith only [h₁]

end Critical.Collar.Node
