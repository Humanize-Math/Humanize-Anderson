import PaperAlignment.DampedDiscount
import PaperAlignment.FixedPoint

/-! Simultaneous test for all vectors in a ball, on the true physical ray. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarRunInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent
namespace Shot

variable {T : ℝ} {a : State} {U : (ℕ → Ω) → Operator}

theorem detector_run (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (hb : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ {w : Input} {s : Gauge W φ m B A} (p : s.Shot (-Critical.Budget.a*A))
      {U : (ℕ → Ω) → Operator} {D : ℝ} {a : State}
      (hw : ∀ᶠ u in 𝓝 w, s.Room u),
      let h := hw.self_of_nhds
      0 < w.2.1.2.1 → ‖direction a‖ ≤ Real.exp (8*A) →
      (ν₀).real (h.safe (s.grid.firstFace (-Critical.Budget.a*A)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
      p.FixedTransport h U → p.Points h (direction a) U D → 0 ≤ D → D ≤ Real.exp (-A/9) →
      ∀ n : ℝ, 1 ≤ n → n ≤ 4*A → ∀ f : UnitTorusL2, ‖f‖ ≤ M →
        let F := p.detectorMean ((n^70)⁻¹) f
        NearLip F w ∧ LocalRay F w (direction a) (Real.exp (-A/100)) ∧
          AffineTest F w a (Real.exp (-A/100)) := by
  filter_upwards [detector_inputs M,large_tests W φ m B hb,eventually_ge_atTop (1000:ℝ),
    eventually_ge_atTop (1000*(16*(1+8/β)^2))] with A htest hh ha hc
  intro w s p U D a hw h hg hv hbad hU hp hd hD
  have he := hh A ⟨le_rfl,by linarith only [ha]⟩ s
  have hy : -A ≤ -Critical.Budget.a*A := by unfold Critical.Budget.a; linarith only [ha]
  obtain ⟨d,hread⟩ := hU.detectors hy (by linarith only [ha])
  intro n hn hu f hf F
  obtain ⟨hs,hσ,hm⟩ := htest hn hu
  have hnorm := (pow_le_pow_left₀ (norm_nonneg f) hf 2).trans hm
  have hq : Real.exp (A/1000) ≤ Real.exp (2*A) :=
    Real.exp_le_exp.mpr (by linarith only [ha])
  have hdamp := hσ.trans hq
  have hfee := hnorm.trans hq
  have hd₀ := detector_near p he hs hdamp hfee hw
  have hd₁ := p.detector_points h he hs hdamp hfee hw hv hbad d
    (hread hs hfee hdamp) hp hd
  rw [p.scan_time h] at hd₁
  have he₁ := detector_discount (β:=β) ha (le_refl A) (by linarith only [hc]) hD hnorm hσ
  have hr := detector_ray p he hs hdamp hfee hw hv hbad
    ((add_le_add hd₁ (le_refl (5*Real.exp (-A)))).trans he₁)
  exact ⟨hd₀,hr,Trajectory.physical_pointtest hg hd₀ hr⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
