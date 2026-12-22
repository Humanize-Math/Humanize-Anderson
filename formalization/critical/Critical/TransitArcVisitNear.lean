import Critical.TransitArcVisitAdjusted
import Critical.TransitArcVisitSync

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitNearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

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

open Lens.FixedTrack



namespace VisitProbe

def stably (s : Gauge W φ m B A) (h : s.Room w) (v : Input) (N : ℝ)
    (k : Option (Grid 4)) (u : Input) : Prop :=
  ∀ (d : s.VisitProbe) (t : Gauge W φ m.half B N) (p : t.Shot d.y)
    (hu : ∀ᶠ u' in 𝓝 u, t.Room u'), -N ≤ d.y → d.y < -β*N →
    RealAxis.HeatSymbol.time (-d.y) ≤ β/2/2 →
    t.Account (Real.exp (2*N)) →
    (ν₀).real (h.safe d.index)ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
    (ν₀).real (hu.self_of_nhds.safe (t.grid.firstFace d.y))ᶜ ≤
      Real.exp (-(crudePrice m.half+2)*N) →
    |d.evalAt h v k - (VisitProbe.mk d.y p).evalAt hu.self_of_nhds v k| ≤
      9*Real.exp (-(N/2))

theorem near {k : Option (Grid 4)} (hk : lowProbe (k.getD 0))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (b : s.Account (Real.exp (2*A)))
    (g : Gauge W φ m B N) (hb : β ≤ 1/2) (he : ⌊A⌋₊ = ⌊N⌋₊)
    (hn : 4*crudePrice m + 1 ≤ N) (hl : N ≤ A) (hu : A ≤ N+1)
    (hv : ‖v‖ ≤ Real.exp (10*N)) :
    ∀ᶠ u in 𝓝 w, stably s hw.self_of_nhds v N k u := by
  let h := hw.self_of_nhds
  let I := { d : s.VisitProbe // (ν₀).real (h.safe d.index)ᶜ ≤
    Real.exp (-(crudePrice m+2)*A) }
  have hy : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have hy' : 0 ≤ crudePrice m.half := by
    linarith only [crudePrice_ge m.half,abs_nonneg m.half.badRate]
  have hp := half_price m hb
  have hc : ∀ i : I, (ν₀).real (h.safe i.val.index)ᶜ ≤ Real.exp (-(multiplier m+2)*(N/2)) := by
    intro i
    refine i.property.trans (Real.exp_le_exp.mpr ?_)
    unfold multiplier
    linarith only [hl,g.pos,mul_le_mul_of_nonneg_left hl hy]
  have ht := (together (fun i : I => i.val) hw v k hc).compare
  filter_upwards [ht,hw.eventually_nhds] with u hu' hw' d t p ht' h₁ h₂ h₃ b' hs hs'
  have hv' : ‖v‖ ≤ Real.exp (10*A) := hv.trans (Real.exp_le_exp.mpr (by linarith only [hl]))
  have h₄ : -A ≤ d.y := by linarith only [hl,h₁]
  have h₅ : RealAxis.HeatSymbol.time (-d.y) ≤ β/2 := by linarith only [h₃,q.beta]
  exact hu' ⟨d,hs⟩
    (measure_shift (d.measured h b h₄ h₅ hw hv' hk hs)
      hy (by linarith) (by linarith) (by linarith only [hn]) hl hu)
    (measure_shift ((VisitProbe.mk d.y p).measured ht'.self_of_nhds b' h₁ h₃ ht' hv hk hs')
      hy' hp.1 hp.2 (by linarith only [hn,hp.1]) le_rfl (by linarith))
    (d.half_test p g he h₁ h₂ hw' ht' v k)

end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
