import Critical.JointScanIdentity

/-! No independent hypothesis on the initial correction. The only
extra inputs here are the selection rate and the raw size of the
coupling and counterterm along the visits. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T H f z₁ c M α : ℝ}


theorem clipped_paid (hor : ∀ n, (v n).p.Origin W φ L B) (hr : rate M < 3)
    {X : ℕ → Space Ω → ℝ}
    (h : ∀ n z, z ∉ changed φ (Seed.copy W 0) B (v n).p.i → X n z = 0) :
    Paid v M X (fun _ => 0) := by
  refine ⟨fun _ => 0,tendsto_const_nhds,3,hr,Eventually.of_forall fun n => ?_⟩
  have hh := (hor n).start
  have hsub : {z | 0 + 0 < ‖X n z‖} ⊆ changed φ (Seed.copy W 0) B (v n).p.i := by
    intro z hz
    by_contra hn
    change 0+0 < ‖X n z‖ at hz
    simp [h n z hn] at hz
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono hsub).trans (hh.price.trans (Real.exp_le_exp.mpr ?_))
  change -180 * (v n).p.N ≤ -3*(v n).p.i.length
  linarith only [hh.high,(v n).p.i.length_pos]

theorem initial_price (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hmic : ∀ n, (v n).site.microscopic)
    (t : Timing v) (b : Alarm.Schedule v) (hα : 1/8 ≤ b.α)
    (hr : rate M < 3) (hH : 0 ≤ H) (hs : Size W φ L B H v) :
    InitialPrice W φ v M b.a b.pos := by
  refine Eventually.of_forall fun j R Q i k => ?_
  let X (n) := centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  let Y (n) := Scan.initial W φ b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  have hx : Paid v M X (fun _ => 0) := Boot.centered_price h hl hb hor hlen hmv hH hs M
    hmic t b hα j R Q i k
  have hy : Paid v M (fun n z => Y n z - X n z) (fun _ => 0) := by
    refine clipped_paid hor hr (fun n z hz => sub_eq_zero.mpr ?_)
    obtain ⟨_,hc⟩ := (hor n).born
    exact initial_eq b.pos hc j _ _ z hz
  exact paid_sum (Z := Y) hlen hx hy (Eventually.of_forall fun n z => by ring)

theorem raw_changes (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ)
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα)
    (hr : rate M < 3) (hH : 0 ≤ H) (hs : Size W φ L B H v) :
    let b := Flux.early t a hα h₂
    Changes v M a hα (siteRaw W φ v b.left b.right) :=
  Scan.raw_changes h hl hb hor hlen hmv hz₁ hu ha hf hp M hmic t a hα h₁ h₂ hm
    (initial_price h hl hb hor hlen hmv hmic t (Flux.early t a hα h₂) h₁ hr hH hs)

end Critical.Shield.Alarm.OffBall.Source.Boot
