import Critical.JointHighFreeze

/-! No removability or strong convergence of the moving unknown is
needed to remove the recent changes from a compact test. The potential
can be frozen at the fine cut by symmetry of both actual samples. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Set Point.High

variable {b : Look Ω m} {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}
    {R : Point.High.Inverse} {h : EuclideanRealL2}

def frozenProduct (b : Look Ω m) (z : Space Ω) (f : EuclideanRealL2) (k : RareWeakPDETest) :=
  let u := scaled (Real.exp b.x) (b.inverse z) ((b.window z).view.adjoint f)
  radiusTime b.x * (⟪(b.window z).view.adjoint k.asLp,-(b.a.pre b.index).V z u⟫_ℂ).re

def Frozen (v : ℕ → Look Ω m) (ω : ℕ → Space Ω)
    (h : EuclideanRealL2) (R : Point.High.Inverse) : Prop :=
  ∀ f k : RareWeakPDETest,
    Tendsto (fun n => (v n).frozenProduct (ω n) f.asLp k) atTop
      (𝓝 (∫ x, h x*k.value x*R f.asLp x))

private def testing (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (ω : ℕ → Space Ω) : TestingScale (fun n => (v n).window (ω n)) where
  period := period hv hN ω
  α := 0
  nonnegative := le_rfl
  τ i := radiusTime (v i.2).x ^ 2
  positive i := sq_pos_of_pos (Mass.pos _)
  small := by
    have hu := ((radii hv hN ω).pow 2).comp iterated_second
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hu
    refine hu.congr fun i => ?_
    change radiusTime (v i.2).x = radiusTime (v i.2).x ^ 2 / radiusTime (v i.2).x
    rw [eq_div_iff (Mass.pos _).ne',sq]

private theorem test_eq {w : ℕ → Window} (d : TestingScale w) (hd : d.α = 0)
    (k : RareWeakPDETest) (i : ℕ × ℕ) :
    d.test k i = (w i.2).view.adjoint k.asLp := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [TestingScale.test,TestingScale.S,terminalSmoothing_repr,hd,zero_mul,zero_mul,neg_zero,
    Real.exp_zero,Complex.ofReal_one,one_mul]

theorem Frozen.products (hp : Frozen v ω h R)
    (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms) : Products v ω h R := by
  intro f
  let d := testing hv hN ω
  refine ⟨d,fun k => ((hp f k).comp iterated_second).congr' ?_⟩
  have he : ∀ᶠ n in atTop,
      (v n).frozenProduct (ω n) f.asLp k =
        (v n).product (ω n) f.asLp (((v n).window (ω n)).view.adjoint k.asLp) := by
    filter_upwards [hz,hN.eventually (eventually_ge_atTop 2),lifted hv hN ω k] with n hn h₂ hk
    have hh := (hv n).unchanged h₂ hn hk
    rw [frozenProduct,product,inner_neg_right,inner_neg_right,← ((v n).a.pre (v n).index).symm,
      ← ((v n).a.pre (v n).j).symm,hh]
  filter_upwards [iterated_second.eventually he] with i hi
  rw [test_eq d rfl]
  exact hi

end PointCut.Look
end Critical.Shield.Method
