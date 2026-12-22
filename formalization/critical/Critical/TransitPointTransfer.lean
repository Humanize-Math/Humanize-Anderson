import Critical.TransitPointThreshold

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ContinuousMap

/-- An observation after the last block. Its earlier derivative is tested
only at the earlier operator, with the narrower heat used for the masks.
The remaining input is one local amplitude moment per later layer. -/
theorem points_after {X : ℝ} (ht : Threshold q X A)
    (hx : -A/100 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) {v : Input}
    {U V : (ℕ → Ω) → UnitTorusOperator}
    {Q : ℕ → (ℕ → Ω) → C(UnitTorus,ℝ)}
    (hm : AEStronglyMeasurable V ν) (hu : AEStronglyMeasurable U ν)
    (he : V =ᵐ[ν] moved (s := s) i₀ j₀ U Q)
    (hk : Cost ν (fun z => energy (backtime_pos s x)
      (r.terminal h v (r.shiftedJet h v U) z)) (prior A/(b₀).S^3))
    (hr : Cost ν (fun z => ‖r.terminal h v (r.shiftedJet h v U) z‖^2) (Real.exp (X*A)))
    (ha : ∀ l ∈ Finset.Ico i₀ j₀, Cost ν (fun z => ‖amplitudeAt h v Q l z‖^2) (prior A)) :
    p.Points h v V (Real.exp (-A/8)) := by
  have h₀ := p.tariff r h ht hx hxy hy
  have h₁ := p.late_warm r h hxy
  have h₂ : backtime s x < (a₀).S/16 := by linarith only [h₁,(a₀).positive]
  have h₃ : backtime s x ≤ (b₀).S/16 := by linarith only [r.backtime_start h,(b₀).positive]
  have hi := p.face_le hxy
  have hp := p.moved_cost r h hw hi hm hu he ha
  have hb := h₀.budget (show 0 ≤ prior A from (Real.exp_pos _).le) (Real.exp_pos _).le ht.rem
  rw [transfer_scale] at hb
  exact p.points_of_earlier r h hw (backtime_pos s x) hi (backtime_le s x) h₂ h₃
    (p.late_vector h ht hy (backtime_pos s x) h₁ h₂) hm hk hr hp hb

end Gauge.Shot
end Critical.Shield.Method.Vary
