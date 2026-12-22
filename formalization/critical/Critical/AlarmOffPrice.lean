import Critical.AlarmPriorPeel
import Critical.JointOffPaths

/-! Raise the cost of the initial exclusions to the requested
off-ball price. The high threshold is needed for clipping the
physical noise, but does not change any projection limit. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance alarmOffPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 114000

variable {β L B H M J : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}

def ticket (H : ℝ) := H/((8/3)*(49/50))

theorem ticket_eq (H : ℝ) : rate (ticket H) = H := by unfold rate ticket; ring

theorem cheap_ticket (b : Faults v (ticket H)) :
    ∀ k, Cheap (supply P) (length v) H (b.bad k) := by
  intro k
  obtain ⟨p,hp,he⟩ := b.negligible k
  rw [ticket_eq] at hp
  refine ⟨p,hp,?_⟩
  filter_upwards [he] with n hn
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hn

theorem Clipping.paid (hc : Clipping W φ H B) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B)
    {X : ℕ → Space Ω → ℝ}
    (h : ∀ n z, z ∉ changed φ (Seed.copy W 0) B (v n).p.i → X n z = 0) :
    Alarm.Paid v (ticket H) X (fun _ => 0) := by
  obtain ⟨p,hp,he⟩ := hc.cheap hl a hr
  refine ⟨fun _ => 0,tendsto_const_nhds,p,(ticket_eq _).trans_lt hp,?_⟩
  filter_upwards [he] with n hn
  have hsub : {z | 0 + 0 < ‖X n z‖} ⊆ changed φ (Seed.copy W 0) B (v n).p.i := by
    intro z hz
    by_contra ht
    change 0+0 < ‖X n z‖ at hz
    simp [h n z ht] at hz
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans hn)

namespace Source.Boot
open Scan

theorem initial_ticket (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hmic : ∀ n, (v n).site.microscopic)
    (t : Timing v) (b : Alarm.Schedule v) (hα : 1/8 ≤ b.α)
    (hc : Clipping W φ H B) (a : Reference v) (hM : 0 ≤ M) (hs : Size W φ L B M v) :
    InitialPrice W φ v (ticket H) b.a b.pos := by
  refine Eventually.of_forall fun j R Q i k => ?_
  let X (n) := centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  let Y (n) := Scan.initial W φ b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  have hx : Alarm.Paid v (ticket H) X (fun _ => 0) := Boot.centered_price h hl hb hor hlen
    hmv hM hs _ hmic t b hα j R Q i k
  have hy : Alarm.Paid v (ticket H) (fun n z => Y n z - X n z) (fun _ => 0) := by
    refine hc.paid hlen a hor (fun n z hz => sub_eq_zero.mpr ?_)
    obtain ⟨_,h₀⟩ := (hor n).born
    exact initial_eq b.pos h₀ j _ _ z hz
  exact paid_sum (Z := Y) hlen hx hy (Eventually.of_forall fun n z => by ring)

end Source.Boot
end Critical.Shield.Alarm.OffBall

