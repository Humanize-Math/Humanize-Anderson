import Critical.ShortBlock
import Critical.AnnulusRateCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseCellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open ShortTest.ShortAt

variable {n : ℕ} (E : Fin n → Set UnitTorus) (hE : ∀ i, MeasurableSet (E i))

/-- The projections are multiplication by the actual disjoint cell indicators. -/
def proj (i : Fin n) : UnitTorusOperator := cellProject (E i) (hE i)

theorem complete (hcover : ∀ x, ∃! i, x ∈ E i) :
    ∑ i, proj E hE i = 1 := by
  have hd : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij ((hcover x).unique hi hj)
  have he : ∀ x, x ∈ ⋃ i, E i := fun x => mem_iUnion.mpr (hcover x).exists
  unfold proj
  rw [← box_eq_sum E hE hd]
  ext f : 1
  apply Lp.ext
  filter_upwards [cellProject_ae _ (MeasurableSet.iUnion hE) f] with x hx
  exact hx.trans (indicator_of_mem (he x) _)

variable (Q : C(UnitTorus,ℝ))
private theorem pointwise (f : UnitTorusL2) :
    ∀ᵐ z ∂(volume : Measure UnitTorus),
      (Screen.multiplication Q f) z = (Q z : ℂ)*f z :=
  torusMultiplication_coe
    ⟨fun z => (Q z : ℂ),Complex.continuous_ofReal.comp Q.continuous⟩ f

def restricted (i : Fin n) := Screen.multiplication Q * proj E hE i

theorem vanish (i : Fin n) (hz : ∀ x ∈ E i, Q x = 0) : restricted E hE Q i = 0 := by
  ext f : 1
  unfold restricted proj
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply]
  apply Lp.ext
  filter_upwards [pointwise Q (cellProject (E i) (hE i) f),cellProject_ae _ (hE i) f,
    Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hm hp h₀
  rw [hm,hp,h₀]
  by_cases hx : x ∈ E i
  · simp [hz x hx]
  simp [hx]

theorem supported (i : Fin n) :
    proj E hE i * restricted E hE Q i * proj E hE i = restricted E hE Q i := by
  unfold restricted proj
  rw [mul_assoc, mul_assoc (Screen.multiplication Q),cellProject_sq]
  ext f : 1
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  apply Lp.ext
  filter_upwards [pointwise Q (cellProject (E i) (hE i) f),cellProject_ae _ (hE i) f,
    cellProject_ae _ (hE i) (Screen.multiplication Q (cellProject (E i) (hE i) f))] with x hm hp hg
  rw [hg]
  by_cases hx : x ∈ E i <;> simp [hx,hm,hp]

theorem split (hcover : ∀ x, ∃! i, x ∈ E i) (f g : UnitTorusL2) :
    ‖⟪f,Screen.multiplication Q g⟫_ℂ‖ ≤
      ∑ i, ‖restricted E hE Q i‖ * ‖proj E hE i f‖ * ‖proj E hE i g‖ := by
  have hs : ∑ i, restricted E hE Q i = Screen.multiplication Q := by
    unfold restricted
    rw [← Finset.mul_sum,complete E hE hcover,mul_one]
  rw [← hs,ContinuousLinearMap.sum_apply,inner_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  conv_lhs => rw [← supported E hE Q i,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left]
  rw [show (proj E hE i).adjoint = proj E hE i from cellProject_adjoint _ _]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm _ ‖proj E hE i f‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((restricted E hE Q i).le_opNorm _) (norm_nonneg _)

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
