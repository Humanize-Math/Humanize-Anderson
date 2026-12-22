import Critical.JointHighTested

/-! The limiting weak equation recovers the unsmoothed products
on the entire sequence. Only one subsequence has to be tested
at positive relative times. -/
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
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {h : EuclideanRealL2}

private theorem of_second {u : ℕ → ℝ} {y : ℝ}
    (hu : Tendsto (fun p => u p.2) rareIteratedLimit (𝓝 y)) :
    Tendsto u atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,hh⟩ := (Filter.eventually_curry_iff.mp (Metric.tendsto_nhds.mp hu ε hε)).exists
  exact hh

theorem Tested.frozen (he : Tested R h) (hl : Limits v ω R)
    (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms) : Frozen v ω h R := by
  intro f k
  obtain ⟨G,hG,hg,ha⟩ := matrices hv hN
  let w n := (v n).window (ω n)
  let d := Direct.cleanScale (w := w) (period hv hN ω)
  have he' (n) : (w n).a = matrixHeat (G n) (hG n) := ha n
  have ht : Tendsto (fun n => (w n).t/(w n).t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (div_self (w n).pos.ne').symm
  have hu := fun n => (hv n).bound (ω n) f.asLp
  have hw := hl.response hv f.asLp
  have hr := ((d.kinetic hG hg he' hu hw k).add
    (d.correction hG hg he' (fun n => (w n).pos) zero_lt_one ht hu hw k)).sub
      (d.forcing k f.asLp)
  have hj := he f k
  have hh : ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ + ⟪k.asLp,Point.High.correction (R f.asLp)⟫_ℝ -
      ⟪k.asLp,f.asLp⟫_ℝ = ∫ x, h x*k.value x*R f.asLp x := by linarith only [hj]
  rw [← hh]
  apply of_second
  refine hr.congr' ?_
  have hi : ∀ᶠ n in atTop,
      (v n).frozenProduct (ω n) f.asLp k =
        (v n).product (ω n) f.asLp (((v n).window (ω n)).view.adjoint k.asLp) := by
    filter_upwards [hz,hN.eventually (eventually_ge_atTop 2),lifted hv hN ω k] with n hn h₂ hk
    have hh := (hv n).unchanged h₂ hn hk
    rw [frozenProduct,product,inner_neg_right,inner_neg_right,← ((v n).a.pre (v n).index).symm,
      ← ((v n).a.pre (v n).j).symm,hh]
  filter_upwards [iterated_second.eventually hi] with p hp
  have ha := (hv p.2).test (ω p.2) f.asLp (d.test k p)
  dsimp only at ha
  have hd : d.test k p = (w p.2).view.adjoint k.asLp :=
    Direct.cleanScale_test (period hv hN ω) _ _
  rw [hd] at ha
  have hc := congrArg (· - (⟪(w p.2).view.adjoint k.asLp,(w p.2).view.adjoint f.asLp⟫_ℂ).re) ha
  dsimp only at hc
  rw [add_sub_cancel_left] at hc
  rw [hp]
  simp only [hd]
  exact hc

set_option maxRecDepth 3500 in
theorem Journey.frozen (a : Journey v W φ L B J rates e K)
    (hl : Limits v ω R) (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (hs : ∃ θ : ℕ → ℕ, ∃ hθ : StrictMono θ, (a.sub hθ).Fields (ω ∘ θ) h) :
    Frozen v ω h R := by
  obtain ⟨θ,hθ,hh⟩ := hs
  have hr : Limits (v ∘ θ) (ω ∘ θ) R := by
    unfold Limits Weak at hl ⊢
    intro k g
    have h₀ := (hl k g).comp hθ.tendsto_atTop
    simp only [Function.comp_def] at h₀ ⊢
    exact h₀
  have hp := (a.sub hθ).products _ hr hh (hθ.tendsto_atTop.eventually hz)
  exact (hr.tested (a.sub hθ).valid (a.sub hθ).large hp).frozen hl a.valid a.large hz

end PointCut.Look
end Critical.Shield.Method
