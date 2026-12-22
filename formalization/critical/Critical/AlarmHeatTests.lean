import Critical.AlarmDiagonal
import FixedMass.RareLinearTestWindows
import FixedMass.RareLinearDiagonal
import FixedMass.PhysicalCoarseHeatTensorLimit

/-! Compact Euclidean tests at mixed positive heat times. Each fixed
rational combination has its own spatial support and window, giving
both its variance limit and deterministic oscillation estimate. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

structure Endpoint where
  f : Coordinates 4 → ℝ
  compact : HasCompactSupport f
  B : ℝ≥0
  regular : LipschitzWith B f
  t : ℕ → ℝ
  positive : ∀ n, 0 < t n
  final : ℝ
  pos : 0 < final
  tendsto : Tendsto t atTop (𝓝 final)

namespace Endpoint
variable (d : Endpoint)

theorem measurable : Measurable d.f := d.regular.continuous.measurable
theorem integrable : Integrable d.f := d.regular.continuous.integrable_of_hasCompactSupport d.compact
theorem lp : MemLp d.f 2 volume := d.regular.continuous.memLp_of_hasCompactSupport d.compact
def test : EuclideanRealL2 := d.lp.toLp d.f

def window {r : ℝ} (hr : 0 < r) (n : ℕ) : C(UnitTorus,ℝ) :=
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  r⁻¹ • unitCoarseDilatedHeatProfile (r := r) (d.positive n) d.f d.measurable d.integrable

def target (d e : Endpoint) := rareLinearDiagonal d.pos e.final d.test e.test

variable (f g : ℕ → Endpoint) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (T : Finset ℕ) (q : T → ℚ)

def tensor (n : ℕ) := physicalCoarseTensorTest (fun j : T => (q j : ℝ))
  (fun j => (f j).window (hr n) n) (fun j => (g j).window (hr n) n)

theorem convert (n : ℕ) :
    letI : Fact (0 < (1 : ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
    tensor f g hr T q n =
      physicalCoarseDilatedHeatTensorTest (r := r n) (fun j : T => (q j : ℝ))
        (fun j => (f j).f) (fun j => (g j).f) (fun j => (f j).measurable)
        (fun j => (g j).measurable) (fun j => (f j).integrable) (fun j => (g j).integrable)
        (s := fun j => (f j).t n) (u := fun j => (g j).t n)
        (fun j => (f j).positive n) (fun j => (g j).positive n) := by
  ext x
  simp only [tensor,window,physicalCoarseDilatedHeatTensorTest,physicalCoarseTensorTest,
    ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem control (hPeriod : Tendsto (fun n => 1/r n) atTop atTop) :
    Tendsto (fun n => Kernel.datum (tensor f g hr T q n)) atTop
      (𝓝 (‖∑ j : T, (q j : ℝ) • target (f j) (g j)‖^2)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      let ψ := tensor f g hr T q n
      (∀ x y, ‖ψ (x,y)‖ ≤ (B/(r n)^2)*coarsePolynomialWeight (r n) x) ∧ ‖ψ‖ ≤ B/(r n)^2 ∧
        ∀ ζ : Fin 3 → UnitTorus,
          (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x ζ - ψ (x,x)^2|) ≤
            (B/r n)*uvVertexDiameter (Fin.cons 0 ζ) := by
  obtain ⟨τ,U,R,hτ,hU,hR,ht,hf,hg⟩ := exists_rareLinearTest_finite_window
    (fun j => (f j).f) (fun j => (g j).f) (fun j => (f j).compact) (fun j => (g j).compact)
    (fun j => (f j).t) (fun j => (g j).t) (fun j => (f j).final) (fun j => (g j).final)
    (fun j => (f j).pos) (fun j => (g j).pos) (fun j => (f j).tendsto) (fun j => (g j).tendsto) T
  have hw : ∀ᶠ n in atTop, ∀ j : T, (f j).t n ∈ Icc τ U ∧ (g j).t n ∈ Icc τ U :=
    ht.mono fun _ hn j => hn j j.2
  constructor
  · have he := norm_sq_rareLinearDiagonal_finset_sum Finset.univ
      (fun j : T => (q j : ℝ)) (fun j => (f j).final) (fun j => (g j).final)
      (fun j => (f j).pos) (fun j => (g j).pos) (fun j => (f j).test) (fun j => (g j).test)
      (fun j => (f j).f) (fun j => (g j).f)
      (fun j => (f j).lp.coeFn_toLp) (fun j => (g j).lp.coeFn_toLp)
    unfold target
    rw [he]
    have h := tendsto_physicalCoarseDilatedHeatTensorTest_diagonal_sq r hr hPeriod
      (fun j : T => (q j : ℝ)) (fun j => (f j).f) (fun j => (g j).f)
      (fun j => (f j).measurable) (fun j => (g j).measurable)
      (fun j => (f j).integrable) (fun j => (g j).integrable)
      (fun j => (f j).t) (fun j => (g j).t) (fun j => (f j).final) (fun j => (g j).final)
      (fun j => (f j).positive) (fun j => (g j).positive)
      (fun j => (f j).pos) (fun j => (g j).pos) (fun j => (f j).tendsto) (fun j => (g j).tendsto)
      hτ hU hR hw (fun j => hf j j.2) (fun j => hg j j.2)
    refine h.congr' (.of_forall fun n => ?_)
    exact congrArg Kernel.datum (convert f g hr T q n).symm
  · obtain ⟨B,hB,h⟩ := exists_physicalCoarseDilatedHeatTensorTest_bounds hτ hU hR
      (fun j : T => (q j : ℝ)) (fun j => (f j).f) (fun j => (g j).f)
      (fun j => (f j).measurable) (fun j => (g j).measurable)
      (fun j => (f j).integrable) (fun j => (g j).integrable)
      (fun j => hf j j.2) (fun j => hg j j.2)
      (fun j => (f j).B) (fun j => (g j).B) (fun j => (f j).regular) (fun j => (g j).regular)
    refine ⟨B,hB,?_⟩
    filter_upwards [hPeriod.eventually_ge_atTop (2*Real.sqrt U),hw] with n hn h₀
    letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
    rw [convert]
    exact h (hr n) hn (s := fun j => (f j).t n) (u := fun j => (g j).t n)
      (fun j => (h₀ j).1) (fun j => (h₀ j).2)

end Endpoint
end Critical.Shield.Alarm

