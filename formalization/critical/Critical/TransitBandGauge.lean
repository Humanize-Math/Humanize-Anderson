import Critical.AlarmBridgeSweep
import Critical.AlarmAlignTransfer
import Critical.CapJoint
import Critical.TransitBand

/-! On a mass fibre with fixed variance the clipped signal is
continuous, even at early exits. On its inner band it agrees with
the scaled physical mean up to the error of the fixed gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBandGaugeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



variable {s} {A R l r : ℝ} {f : ℝ → State}

theorem Ridge.stopped_cont (h : s.Ridge J R A)
    (hf : ContinuousOn f (Icc l r))
    (hs : ∀ t ∈ Icc l r, Trajectory.Body.Safe β J N (f t)) :
    ContinuousOn (fun t => s.stopped R A (f t)) (Icc l r) := by
  let g : ℝ × ℝ → State := fun z => f z.2
  have hc : ContinuousOn g (Rect l r) :=
    hf.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have he := h.sweep hc (fun z hz => hs _ hz.2)
  exact (he.joint h.positive).comp (f := fun x => ((0:ℝ),x))
    (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨left_mem_Icc.mpr zero_le_one,hx⟩)

theorem Works.at_signal (h : s.Works J R) (hx : Trajectory.Body.Safe β J N x)
    (hi : Interior (s.sample x) P R u) :
    |u - Real.exp (-β*N)^2*s.mark x/(s.sample x).i.variance| ≤ R/60 := by
  rw [hi.actual,terminalValue,s.terminal,← sub_div,abs_div,
    abs_of_pos (s.sample x).i.variance_pos,div_le_iff₀ (s.sample x).i.variance_pos]
  exact h.scale _ hx (fun i h₁ t h₂ _ => (hi.bound _ h₁ _ h₂).le)

theorem Ridge.between (h : s.Ridge J R A) (w : s.Works J R)
    {v : ℝ} (hv : 0 < v) (hf : ContinuousOn f (uIcc l r))
    (hs : ∀ t ∈ uIcc l r, Trajectory.Body.Safe β J N (f t))
    (hq : ∀ t ∈ uIcc l r, (s.sample (f t)).i.variance = v)
    (h₁ : |s.stopped R A (f l)| ≤ 7/8*R) (h₂ : |s.stopped R A (f r)| ≤ 7/8*R)
    (hmono : ∀ a b, Icc a b ⊆ uIcc l r → a ≤ b →
      (∀ t ∈ Icc a b, Interior (s.sample (f t)) P R (s.stopped R A (f t))) →
      s.mark (f b) ≤ s.mark (f a)) :
    ∀ t ∈ uIcc l r, Interior (s.sample (f t)) P R (s.stopped R A (f t)) := by
  have hi (t : ℝ) (ht : t ∈ uIcc l r) (hu : |s.stopped R A (f t)| ≤ R) :=
    retained (s.valid (hs t ht)) h.positive h.gap (h.radial _ (hs t ht)) hu
  let G := fun t => Real.exp (-β*N)^2*s.mark (f t)/v
  have he (t : ℝ) (ht : t ∈ uIcc l r) (hu : |s.stopped R A (f t)| ≤ R) :
      |s.stopped R A (f t)-G t| ≤ R/60 := by
    have hh := w.at_signal (hs t ht) (hi t ht hu)
    rwa [hq t ht] at hh
  intro t ht
  apply hi t ht
  refine Critical.Shooting.band_between (h.stopped_cont hf hs) h.positive he ?_ h₁ h₂ t ht
  intro a b hab ho hsmall
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hmono a b hab ho (fun z hz => hi _ (hab hz) (hsmall _ hz))) (sq_nonneg _)) hv.le

end Gauge
end Critical.Shield.Method.Vary
