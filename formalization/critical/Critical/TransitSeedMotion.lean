import Critical.TransitSeedAverage
import Critical.TransitSeedAvailable
import Critical.RollingMeter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSeedMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


def snapshot (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (Z : ℝ) (f : Fourier → ℝ) : ℝ :=
  ∫ ω, f (realPart (kernel16 (Seed.View.observed
    ((a.pre (a.r.firstFace (-Critical.Budget.a*Z))).A ω) a.a Z)))
    ∂(law P : Measure (Space Ω))

theorem snapshot_sync {b : Course (Space Ω) m}
    (h : Sync a b) (P : ProbabilityMeasure Ω)
    (hc : Seed.View.Charges q b.N Z) (ht : b.τ ≤ Real.exp (-b.N)^2) (ha : a.N ≤ b.N)
    (f : Fourier → ℝ) :
    snapshot P a Z f = snapshot P b Z f := by
  have hx : b.r.logPoint 0 ≤ -b.N := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    have he := Real.log_le_log (Real.sqrt_pos.mpr (b.r.pos 0))
      (Real.sqrt_le_sqrt (b.r.start.trans_le ht))
    rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
  obtain ⟨hl,hu,hv⟩ := Seed.View.interval hc
  obtain ⟨he,hp⟩ := b.r.first_match a.r h.start.symm (hx.trans hl)
    ((hu.trans hv).trans_eq (final_radius b).symm)
    ((hu.trans hv).trans ((mul_le_mul_of_nonpos_left ha
      (neg_nonpos.mpr q.beta.le)).trans_eq (final_radius a).symm))
  rw [snapshot,snapshot,← he,h.symbol,h.phase _ (fun l h => (hp l h).symm)]

namespace Gauge
variable (s : Gauge W φ m B L)

open Classical in
def test (Z : ℝ) (f : Fourier → ℝ) (w : Input) : ℝ :=
  if h : 0 < -w.1 then snapshot P (s.fixedCourse h w.2.1) Z f else 0

theorem measured (v : Gauge W φ m B M) (h : v.Viewed x Z) (hl : L ≤ M)
    (he : ⌊M⌋₊ = ⌊L⌋₊) {f : Fourier → ℝ} (hf : Controlled Z f) :
    h.anchor.average f = snapshot P (s.fixedCourse v.pos x) Z f := by
  rw [s.fixed_rolling hl,snapshot_sync (s.rolling_sync v x hl he) P h.charges h.tape.top hl]
  exact h.average hf

end Gauge
end Critical.Shield.Method.Vary
