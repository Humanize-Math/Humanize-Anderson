import Critical.ResetContact
import Critical.RollingJoint

/-! Continuity of the full response on the countable strips used
to pass to one-sided limits at an integer. Invert only bounded
operators. No continuity of a chosen eigenbasis is required. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact Topology
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

private def respond (a : RealAxis.HeatSymbol) (V : UnitTorusOperator) (t : ℝ) :=
  let K := green a (radiusTime t)
  let c := cutoffGreenSymbol (radiusTime t) 1
  ((c⁻¹:ℝ):ℂ) • ((K * Ring.inverse (1-(-V)*K)) e₀)

private theorem respond_eq (y : Contact (Space Ω) β) (z : Space Ω) :
    respond y.a (y.b.V z) (-y.s) = y.response z := by
  let R := y.G z
  let K := y.a.shortGreen y.s
  let U := y.b.V z
  have hh : K - R = R*U*K := by
    have hu := inverse_step (H := -U) (y.inverse z) y.frozen_free (fun u => by
      rw [y.screened_add z,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
    rw [mul_neg,neg_mul] at hu
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hu).trans (neg_neg _))
  have hi : IsUnit (1 - (-U)*K) :=
    (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
  have he : R*(1-(-U)*K) = K := by
    rw [neg_mul,sub_neg_eq_add,mul_add,mul_one,← mul_assoc,← hh,add_sub_cancel]
  have hr : K*Ring.inverse (1-(-U)*K) = R := by
    conv_lhs => lhs; rw [← he]
    rw [mul_assoc,Ring.mul_inverse_cancel _ hi,mul_one]
  unfold respond
  dsimp only
  rw [y.green_eq]
  exact congrArg (fun T : UnitTorusOperator => ((y.base⁻¹:ℝ):ℂ) • T e₀) hr

variable {D : Set ℝ} {M : ℝ → ℝ} {f : ℝ → Trajectory.Body} {t : ℝ}

private theorem continuous_operator (a : ℝ → Course (Space Ω) m)
    (hc : ContinuousOn (fun r => green (a r).a (radiusTime t)) D)
    (hv : ∀ᵐ z ∂supply P, ContinuousOn (fun r => ((a r).pre i).V z) D)
    (hx : ∀ r ∈ D, ∃ y, Solution (a r) i t y) :
    ∃ U : ℝ → Space Ω → UnitTorusL2,
      (∀ r ∈ D, ∀ y, Solution (a r) i t y → U r = y.response) ∧
        ∀ᵐ z ∂supply P, ContinuousOn (fun r => U r z) D := by
  let V (r : ℝ) := ((a r).pre i).V
  let K (r : ℝ) := green (a r).a (radiusTime t)
  refine ⟨fun r z => respond (a r).a (V r z) t,?_,?_⟩
  · intro r _ y hy
    funext z
    have hh := respond_eq y z
    rw [hy.symbol,hy.phase,hy.time] at hh
    exact hh
  filter_upwards [hv] with z hz
  have hh : ContinuousOn (fun r => Ring.inverse (1 - (-V r z)*K r)) D := by
    intro r hr
    obtain ⟨y,hy⟩ := hx r hr
    have hh := (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
    rw [← y.green_eq,hy.symbol,hy.phase,hy.time] at hh
    change IsUnit (1 - (-V r z)*K r) at hh
    obtain ⟨v,hv⟩ := hh
    have he : ContinuousAt Ring.inverse (1 - (-V r z)*K r) :=
      hv ▸ NormedRing.inverse_continuousAt v
    exact he.comp_continuousWithinAt (f := fun x => 1 - (-V x z)*K x)
      (continuousWithinAt_const.sub ((hz r hr).neg.mul (hc r hr)))
  change ContinuousOn (fun r => (((cutoffGreenSymbol (radiusTime t) 1)⁻¹:ℝ):ℂ) •
    ((K r * Ring.inverse (1 - (-V r z)*K r)) e₀)) D
  exact continuousOn_const.smul ((ContinuousLinearMap.apply ℂ UnitTorusL2 e₀).continuous.comp_continuousOn
    (hc.mul hh))

theorem continuous_response (s : Gauge W φ m B N) (hM : ContinuousOn M D)
    (hf : ContinuousOn f D) (hl : ∀ r ∈ D, N ≤ M r)
    (hu : ∀ r ∈ D, M r ≤ (⌊N⌋₊:ℝ)+1)
    (hs : ∀ r ∈ D, Trajectory.Body.Safe β J (M r) (f r))
    (hd : D.Countable) (hi : i ≤ s.grid.k) (ht : t ∈ s.grid.arc i) :
    ∃ U : ℝ → Space Ω → UnitTorusL2,
      (∀ r ∈ D, ∀ y, Solution (s.rolling (M r) (f r)) i t y → U r = y.response) ∧
        ∀ᵐ z ∂supply P, ContinuousOn (fun r => U r z) D := by
  let p := s.path M f hf hl hs
  have he : Continuous (fun r : ℝ => (r,t)) := continuous_id.prodMk continuous_const
  have hx : MapsTo (fun r => (r,t)) D (D ×ˢ Set.univ) := fun r hr => ⟨hr,mem_univ t⟩
  have hc := (p.inverse (I := Set.univ)).comp he.continuousOn hx
  simp only [Function.comp_def] at hc
  exact continuous_operator (i := i) (t := t) (P := P)
    (fun r => s.rolling (M r) (f r)) hc (s.rolling_phases M f hM hf hl hu hs hd hi)
    (fun r hr => rolling_solution s (hs r hr) (hl r hr) (hu r hr) hi ht)

end Critical.Shield.Reset
