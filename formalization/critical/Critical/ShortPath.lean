import Critical.NuclearPath
import Critical.PhysicalDamping
import Critical.ShortFamily

/-! §13. Couple the physical inverse and the screened inverse on the
same residual product space. Insertion proceeds at positive damping.
Only the two real endpoint laws are assumed stationary. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1200000

/-- Adding the correction and removing the damping at the screened end.
T and S already include the imaginary shift. -/
structure ScreenEnd (B R : UnitTorusOperator) (C δ : ℝ) where
  T : RealAxis.Hamiltonian
  S : RealAxis.Hamiltonian
  L : UnitTorusOperator
  U : UnitTorusOperator
  F : ℝ
  D : ℝ
  correction : ∀ f : UnitTorusDomain, S f = T f + L f
  left : IsDomainInverse T B
  right : IsDomainInverse S U
  smooth : NuclearTail L F 0
  cut : Damping R U D δ
  budget : ‖B‖*F*‖U‖ + D ≤ C

theorem ScreenEnd.tail {B R : UnitTorusOperator} {C δ : ℝ}
    (p : ScreenEnd B R C δ) : NuclearTail (B-R) C δ := by
  have hh := (screen_tail p.correction p.left p.right p.smooth).add p.cut.tail.neg
  rw [neg_sub,sub_add_sub_cancel,zero_add] at hh
  exact hh.mono p.budget le_rfl

variable {Z : Type*} [MeasurableSpace Z] {μ : Law} {B ξ a N : ℝ}
  (q : Projected Z μ B ξ a N) (p : Translates) (σ r c : ℝ)

/-- The total comparison budget consists of four terms: the two
spectral cuts, the insertion cost, the screening correction, and the
probabilities of either exception. -/
structure Coupling (Y : Z × ℝ → ℝ) (shift : ℝ) where
  A : Z × ℝ → UnitTorusOperator
  I : Z × ℝ → UnitTorusOperator
  D : Z × ℝ → UnitTorusOperator
  R : Z × ℝ → UnitTorusOperator
  H : ℝ
  C : ℝ
  δ : ℝ
  pos : 0 ≤ σ ∧ 0 ≤ C ∧ 0 ≤ δ
  version : ∀ ω, q.model.X ω = kernel16 (A ω)
  real : ∀ ω ∉ q.interpolated.excluded, IsDomainInverse (q.model.A ω) (A ω)
  damp : ∀ ω ∉ q.interpolated.excluded, IsDomainInverse
    (RealAxis.damp (q.model.A ω) (Complex.I*(σ:ℂ))) (I ω)
  path : NuclearPath (normalProduct q.model.p : Measure (Z × ℝ)) I D q.stages H
  complete : path.m = q.stages.k
  screen : ∀ ω ∉ q.interpolated.excluded, Nonempty (ScreenEnd (D ω) (R ω) C δ)
  left_meas : Measurable (fun x : (Z × ℝ) × UnitTorus => p.eval (A x.1) x.2)
  right_meas : Measurable (fun x : (Z × ℝ) × UnitTorus => p.eval (R x.1) x.2)
  stationary : ∀ L ∈ ({A,R} : Set (Z × ℝ → UnitTorusOperator)), ∀ z,
    (normalProduct q.model.p : Measure (Z × ℝ)).map (fun ω => p.eval (L ω) z) =
    (normalProduct q.model.p : Measure (Z × ℝ)).map (fun ω => p.eval (L ω) 0)
  changed : Set (Z × ℝ)
  changed_meas : MeasurableSet changed
  unchanged : ∀ ω ∉ changed, p.eval (R ω) 0 - shift = Y ω
  budget : 4*|r|^3 / p.w^2 *
    ((σ/Real.exp (6*N)^2 + δ)*p.C +
      (σ * (4 * Real.exp (2*ξ*N)) * (q.C * Real.exp (4*q.β*N)) + H + C)*(p.B*p.w^4)) +
    B*Real.exp (-a*N) * 2 + (normalProduct q.model.p : Measure (Z × ℝ)).real changed * 2 ≤
      c/12*r^11

namespace Coupling
variable {q p σ r c} {Y : Z × ℝ → ℝ} {shift : ℝ} (h : Coupling q p σ r c Y shift)
def cost (ω : Z × ℝ) := q.dampingCost σ ω + nuc (h.I ω - h.D ω) + h.C

theorem operators (ω : Z × ℝ) (hω : ω ∉ q.interpolated.excluded) :
    NuclearTail (h.A ω - h.R ω) (h.cost ω) (σ/Real.exp (6*N)^2 + h.δ) := by
  have h₁ := (q.damping hω h.pos.1 (h.real ω hω) (h.damp ω hω)).some.tail
  have h₂ := (h.path.nuclear_end ω).tail
  have h₃ := (h.screen ω hω).some.tail
  simpa only [cost,sub_add_sub_cancel,add_zero] using (h₁.add h₂).add h₃

theorem integral : (∫ ω, h.cost ω ∂(normalProduct q.model.p : Measure (Z × ℝ))) ≤
    σ * (4 * Real.exp (2*ξ*N)) * (q.C * Real.exp (4*q.β*N)) + h.H + h.C := by
  have hi := q.dampingCost_integrable σ
  have hj := h.path.integral_end
  unfold cost
  have hs : Integrable (fun ω => q.dampingCost σ ω + nuc (h.I ω - h.D ω))
      (normalProduct q.model.p : Measure (Z × ℝ)) := hi.add hj
  rw [integral_add hs (integrable_const _), integral_add hi hj,integral_const,
    measureReal_univ_eq_one,one_smul]
  exact add_le_add (add_le_add (q.dampingCost_integral h.pos.1) h.path.tracecomp) le_rfl

def comparison (ℓ : Test) (hℓ : ∀ R, ℓ.val (kernel16 R) = p.eval R 0) :
    Comparison (normalProduct q.model.p) Y (testLaw ℓ μ) shift r c where
  p := p
  A := h.A
  R := h.R
  left_meas := h.left_meas
  right_meas := h.right_meas
  left_law z := by
    refine (h.stationary h.A (by simp) z).trans ?_
    rw [testLaw,ProbabilityMeasure.toMeasure_map,← q.model.law,
      Measure.map_map ℓ.val.continuous.measurable q.model.measurable]
    exact congrArg (fun f => Measure.map f (normalProduct q.model.p : Measure (Z × ℝ)))
      (funext fun ω => by rw [Function.comp_apply,h.version,hℓ])
  right_law := h.stationary h.R (by simp)
  poles := q.interpolated.excluded
  poles_meas := q.interpolated.excluded_measurable
  D := h.cost
  nonneg ω := add_nonneg (add_nonneg (q.dampingCost_nonneg h.pos.1 ω)
    (h.path.nuclear_end ω).nonneg) h.pos.2.1
  cost := ((q.dampingCost_integrable σ).add h.path.integral_end).add (integrable_const _)
  δ := σ/Real.exp (6*N)^2 + h.δ
  tail := add_nonneg (div_nonneg h.pos.1 (sq_nonneg _)) h.pos.2.2
  operators := h.operators
  changed := h.changed
  changed_meas := h.changed_meas
  unchanged := h.unchanged
  budget := by
    apply le_trans _ h.budget
    have hh : (normalProduct q.model.p : Measure (Z × ℝ)).real q.interpolated.excluded ≤
        B * Real.exp (-a*N) := by
      change (normalProduct q.interpolated.p : Measure (Z × ℝ)).real q.interpolated.excluded ≤ _
      rw [Interpolated.excluded,Measure.real,measure_toMeasurable]
      exact q.interpolated.bad_prob
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h.integral (mul_nonneg p.Bpos (by positivity))))
        (by positivity)) (mul_le_mul_of_nonneg_right hh (by norm_num))) le_rfl

end Coupling
end Critical.ShortTest
