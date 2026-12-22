import Critical.JointOffWindow
import Critical.AlarmPlateTests

/-! Exceptional sets for the jitter field may be excluded at any
larger fixed price. Pass the inspected plate equations directly to
the conditional small-ball estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {β L B J H M : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem retag (a : Faults v M) (hc : ∀ k, Cheap (supply P) (length v) H (a.bad k)) :
    ∃ (R : ℝ) (b : Faults v R), rate R = max (rate M) H ∧ b.bad = a.bad := by
  let R := max (rate M) H / ((8/3)*(49/50))
  have hr : rate R = max (rate M) H := by unfold R rate; ring
  refine ⟨R,⟨a.bad,?_⟩,hr,rfl⟩
  intro k
  rw [hr]
  rcases max_choice (rate M) H with h|h
  · rw [h]; exact a.negligible _
  rw [h]
  obtain ⟨b,hb,ht⟩ := hc k
  refine ⟨b,hb,?_⟩
  filter_upwards [ht] with n hn
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (s := a.bad k n)
    (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hn

theorem observed {a : Faults v M} {hr : ∀ n, (v n).p.Origin W φ L B}
    {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
    (b : Inspected hr F X a.bad J) (hl : Tendsto (length v) atTop atTop)
    (hc : ∀ k, Cheap (supply P) (length v) H (a.bad k)) :
    ∃ c : Faults v M, (∀ k, Cheap (supply P) (length v) H (c.bad k)) ∧
      Observed hr F X c.bad J := by
  obtain ⟨R,a',hR,ha⟩ := retag a hc
  rw [← ha] at b
  obtain ⟨c,ho⟩ := b.observed (a := a') hl
  have hh (k : ℕ) := c.negligible k
  simp only [hR] at hh
  refine ⟨⟨c.bad,?_⟩,?_,ho⟩
  · intro k
    obtain ⟨d,hd,h⟩ := hh k
    exact ⟨d,(le_max_left _ _).trans_lt hd,h⟩
  · intro k
    obtain ⟨d,hd,h⟩ := hh k
    refine ⟨d,(le_max_right _ _).trans_lt hd,?_⟩
    filter_upwards [h] with n hn
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn

structure PlateTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J H : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (a : Faults v M),
      (∀ k, Cheap (supply P) (length v) H (a.bad k)) ∧
      Inspected (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) a.bad J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧
        ∃ e : Signs v M step, (∀ k, Cheap (supply P) (length v) H (e.bad k)) ∧
        Inspected (fun n => origin _ (v n).allowed) e.f₀ e.siteX e.bad J

theorem PlateTests.tests (a : PlateTests W φ m L B scope J H) :
    Tests W φ m L B scope J H := by
  refine ⟨a.origin,a.family,?_,?_⟩
  · intro v M hl hm hp hs ht
    obtain ⟨r,f,g,b,hb,he⟩ := a.initial v M hl hm hp hs ht
    obtain ⟨c,hc,ho⟩ := observed he hl hb
    exact ⟨r,f,g,c,hc,ho⟩
  · intro v M hl hm hp hs ht step
    obtain ⟨r,e,hb,he⟩ := a.later v M hl hm hp hs ht step
    obtain ⟨c,hc,ho⟩ := observed (a := e.toFaults) he hl hb
    exact ⟨r,{e with toFaults := c},hc,ho⟩

end Critical.Shield.Alarm.OffBall

