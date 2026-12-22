import Critical.PivotActual
import PaperAlignment.InitialData

/-! Initial data for the measured mass, variance and kinetic rows.
Here a is the unscaled mass velocity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}



namespace Shooting

theorem T_init (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hc : 1 ≤ C) (hp : w ∈ Gauge.Plate β J A)
    (hm : Measured h p hu w hg hq s hw n r R) :
    ∃ (e : Gauge.Bounds) (a b : ℝ),
      let g := w.2.1.2.1
      let d := Gauge.leading w.2.1
      let s₀ := Tangent.Radii.radius N A θ 0
      let ℓ := s₀ / Real.exp w.1
      let T := s.measurements p hu hw e
      s₀^2*|a| ≤ 2*C*(g*ℓ^2)^2 ∧
      |b+d*(g^2)^2| ≤ C*(g^2)^2*N^(-1/50:ℝ) ∧
      T.m 0 (1,s₀^2*a,b,0) = 0 ∧ T.b 0 (1,s₀^2*a,b,0) = 0 ∧
      Tangent.Origin.initialData T (s₀^2*a) b C g (g*N^(-1/50:ℝ)) (1/20) (N^(1/2000:ℝ)) ∧
      ∀ a' b', T.m 0 (1,s₀^2*a',b',0) = 0 → T.b 0 (1,s₀^2*a',b',0) = 0 →
        a' = a ∧ b' = b := by
  obtain ⟨e,hl,hb⟩ := hm
  obtain ⟨h₁,h₂⟩ := Gauge.Plate.limits hp s.pos.le
  have hd := (Gauge.leading_le hp.2.2 (by linarith only [hu]) (s.pos.trans_le h₁)).2.trans hc
  have hs := hl.estimates hd (h.short_bound p h₁ h₂ hq)
  obtain ⟨a,b,hf,huniq⟩ := hs.solve (zero_le_one.trans h.ready.large) hg (tolerance h)
  have he := hl.localized hf.slope hf.mass
  obtain ⟨hi,_,_⟩ := hb a b hf he
  let s₀ := Tangent.Radii.radius N A θ 0
  have hpos : 0 < s₀^2 := sq_pos_of_pos (p.pos (Nat.zero_le _))
  have hz : s₀^2*(a/s₀^2) = a := by field_simp
  refine ⟨e,a/s₀^2,b,?_⟩
  dsimp only
  rw [hz]
  refine ⟨?_,hf.drift,hf.mass,hf.variance,
    Tangent.Origin.initialData_of_readings hf.mass hf.variance hi,?_⟩
  · rw [abs_div,abs_of_pos hpos,mul_div_cancel₀ _ hpos.ne']
    simpa only [Tangent.Radii.amplitude,Tangent.Radii.stretch,neg_neg] using he
  intro a' b' hm hv
  obtain ⟨h₃,h₄⟩ := huniq _ _ hm hv
  exact ⟨(eq_div_iff hpos.ne').mpr ((mul_comm _ _).trans h₃),h₄⟩

end Shooting
end Critical.Shield.Method.Vary
