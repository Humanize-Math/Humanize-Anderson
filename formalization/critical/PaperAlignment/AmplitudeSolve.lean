import PaperAlignment.AmplitudeChart
import PaperAlignment.AmplitudeDecay
import PaperAlignment.AmplitudeMixed

/-! The three scalar conditions are imposed exactly. The endpoint map
is square only after restricting both the input amplitude and the
kinetic output. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Tangent
variable {p : Tangent.Budget} {M n : ℝ} (T : MatrixTrial MatrixData p M)

def insert : Data ℝ →ₗ[ℝ] Data MatrixData where
  toFun x := (x.1,x.2.1,x.2.2 • scalarLine)
  map_add' x y := Prod.ext rfl (Prod.ext rfl (add_smul _ _ _))
  map_smul' c x := Prod.ext rfl (Prod.ext rfl (mul_smul _ _ _))

def restrictEnd : Data MatrixData →ₗ[ℝ] Data ℝ where
  toFun x := (x.1,x.2.1,axisRead x.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def threeRows : (ℝ × Data ℝ) →ₗ[ℝ] Data ℝ :=
  restrictEnd.comp (T.endpoint.comp ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap insert))

def LastAxis : Prop :=
  ∀ l x, axisRead (T.endpoint (l,insert x)).2.2 = 0 →
    ‖(T.endpoint (l,insert x)).2.2‖ ≤ p.g * (T.series l (insert x)).F p.J

variable {T}

theorem axis_terminal (h : LastAxis T) {l : ℝ} {x : Data ℝ}
    (hz : threeRows T (l,x) = 0) : AxisEnd p (T.series l (insert x)) := by
  change ((T.endpoint (l,insert x)).1, (T.endpoint (l,insert x)).2.1,
    axisRead (T.endpoint (l,insert x)).2.2) = 0 at hz
  simp only [Prod.mk_eq_zero] at hz
  refine ⟨(T.mass l _).symm.trans hz.1,?_,(T.variance l _).symm.trans hz.2.1⟩
  rw [← T.kinetic,abs_norm]
  exact h l x hz.2.2

theorem scalar_solve (h : LastAxis T) (l : ℝ) :
    ∃! x : Data ℝ, threeRows T (l,x) = 0 := by
  let A := (threeRows T).comp (LinearMap.inr ℝ ℝ (Data ℝ))
  have hi : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨hm,hb,hz⟩ := (T.chain 0 (insert x)).axis_trivial (axis_terminal h hx) (by simp)
    change ‖x.2.2 • scalarLine‖ = 0 at hz
    rw [scalar_norm,abs_eq_zero] at hz
    exact Prod.ext hm (Prod.ext hb hz)
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi (-threeRows T (l,0))
  have he (y : Data ℝ) : threeRows T (l,y) = 0 ↔ A y = -threeRows T (l,0) := by
    rw [← add_eq_zero_iff_eq_neg]
    change _ ↔ threeRows T (0,y) + threeRows T (l,0) = 0
    rw [← map_add]
    simp
  exact ⟨x,(he x).mpr hx,fun y hy => hi (((he y).mp hy).trans hx.symm)⟩

#print axioms scalar_solve
end Critical.Amplitude
