import Critical.SpatialKernelConverge

/-! Pairing a strong probe with a weak real response in expanding
windows.  Neither of the two comparison sequences need be real. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

namespace ApproxLift
variable {b : ℕ → Window} {X Y U V : ℕ → UnitTorusL2} {g : EuclideanRealL2}

private theorem real_lift (a : Window) (h : unitTorusL2Conjugation u = u)
    (f : EuclideanRealL2) :
    ⟪a.view.adjoint f,u⟫_ℂ = (⟪f,a.view u⟫_ℝ : ℂ) := by
  have he := inner_unitTorusL2Conjugation (a.view.adjoint f) u
  rw [a.lift_real,h] at he
  rw [← a.lift_pair]
  exact (Complex.conj_eq_iff_re.mp he.symm).symm

private theorem left_limit (h : Tendsto U atTop (𝓝 0)) {C : ℝ}
    (hb : ∀ᶠ n in atTop, ‖V n‖ ≤ C) :
    Tendsto (fun n => ⟪U n,V n⟫_ℂ) atTop (𝓝 0) := by
  have he := h.norm.mul_const C
  rw [norm_zero,zero_mul] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ he)
  filter_upwards [hb] with n hn
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

private theorem right_limit (h : Tendsto V atTop (𝓝 0)) {C : ℝ}
    (hb : ∀ᶠ n in atTop, ‖U n‖ ≤ C) :
    Tendsto (fun n => ⟪U n,V n⟫_ℂ) atTop (𝓝 0) := by
  have hh := Complex.continuous_conj.continuousAt.tendsto.comp (left_limit h hb)
  simpa only [Function.comp_def,inner_conj_symm,map_zero] using hh

theorem weak_pair (h : ApproxLift b X f) (hr : ∀ n, unitTorusL2Conjugation (U n) = U n)
    (hu : ∀ n, ‖U n‖ ≤ C)
    (hw : Tendsto (fun n => ⟪f,(b n).view (U n)⟫_ℝ) atTop (𝓝 0))
    (hv : Tendsto (fun n => V n - U n) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪X n,V n⟫_ℂ) atTop (𝓝 0) := by
  have he : Tendsto (fun n => ⟪(b n).view.adjoint f,U n⟫_ℂ) atTop (𝓝 0) := by
    simp_rw [fun n => real_lift _ (hr n) f]
    simpa only [Complex.ofReal_zero] using
      (show Tendsto (fun n => (⟪f,(b n).view (U n)⟫_ℝ:ℂ)) atTop (𝓝 (↑(0:ℝ):ℂ)) from
        Complex.continuous_ofReal.continuousAt.tendsto.comp hw)
  have hc := right_limit hv h.bound
  unfold ApproxLift at h
  have hh := (hc.add (left_limit h (.of_forall hu))).add he
  rw [add_zero,add_zero] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  rw [inner_sub_left,inner_sub_right]
  abel

theorem tracks (h : ApproxLift (windows v z) X f)
    (hr : ∀ n, (v n).p.Origin Wn φ L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hv : Tendsto (fun n => V n - ((r.track n).u 0 g : UnitTorusL2)) atTop (𝓝 0))
    (hy : ApproxLift (windows v z) Y (r.R 0 g)) :
    Tendsto (fun n => ⟪X n,V n-Y n⟫_ℂ) atTop (𝓝 0) := by
  let w := windows v z
  let u n := ((r.track n).u 0 g : UnitTorusL2)
  let y n := (w n).view.adjoint (r.R 0 g)
  have he : ApproxLift w y (r.R 0 g) := by
    simp only [ApproxLift,y,sub_self]
    exact tendsto_const_nhds
  refine h.weak_pair (U := fun n => u n-y n)
    (C := (10*q.setup.δ)⁻¹*‖g‖ + ‖r.R 0 g‖) ?_ ?_ ?_ ?_
  · intro n
    unfold u y
    rw [map_sub,(r.track n).u_real (hr n),(w n).lift_real]
  · intro n
    exact (norm_sub_le _ _).trans (add_le_add (r.bound _ _ _) ((w n).lift_norm _))
  · have hh := ((r.limits 0).weak f g).sub
      ((tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) (he.view hp))
    rw [sub_self] at hh
    simpa only [map_sub,inner_sub_right] using hh
  · unfold ApproxLift at hy
    have hh := hv.sub hy
    rw [sub_zero] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    dsimp only [u,y,w]
    abel

end ApproxLift

end Critical.Shield.Spatial
