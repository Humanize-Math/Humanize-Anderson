import Critical.AlarmOffPrice
import PaperAlignment.FormShortInitial

/-! Control the discrepancy with the unclipped white noise. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance thinSelection141Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ
set_option synthInstance.maxHeartbeats 114000

variable {β L B H M J : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}

namespace Source.Boot
open Scan

theorem initial_ticket_σ (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hmic : ∀ n, (v n).site.microscopic)
    (t : Timing v) (b : Alarm.Schedule v) (hα : σₕ ≤ b.α)
    (hc : Clipping W φ H B) (a : Reference v) (hM : 0 ≤ M) (hs : Size W φ L B M v) :
    InitialPrice W φ v (ticket H) b.a b.pos := by
  refine Eventually.of_forall fun j R Q i k => ?_
  let X (n) := centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  let Y (n) := Scan.initial W φ b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  have hx : Alarm.Paid v (ticket H) X (fun _ => 0) := Boot.centered_price_σ h hl hb hor hlen
    hmv hM hs _ hmic t b hα j R Q i k
  have hy : Alarm.Paid v (ticket H) (fun n z => Y n z - X n z) (fun _ => 0) := by
    refine hc.paid hlen a hor (fun n z hz => sub_eq_zero.mpr ?_)
    obtain ⟨_,h₀⟩ := (hor n).born
    exact initial_eq b.pos h₀ j _ _ z hz
  exact paid_sum (Z := Y) hlen hx hy (Eventually.of_forall fun n z => by ring)

end Source.Boot
end Critical.Shield.Alarm.OffBall
