import Critical.AlarmOffExclude

/-! Conditional exclusion uses two independent inputs from the
same profiles. Spatial locality supplies an exterior statistic,
and the cost estimates supply negligible exceptions. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance alarmOffSettledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 114000

variable {β L B H M J : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}


def Settled (hr : ∀ n, (v n).p.Origin W φ L B) (A : ℕ → Set (Space Ω)) (H J : ℝ) :=
  ∃ (F : ℕ → EuclideanRealL2) (X : ℕ → Space Ω → ℕ → ℝ) (b : Faults v (ticket H)),
    Exterior (supply P) (length v) H A X ∧ ByMasks hr F X b.bad J

theorem raw_settled (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W φ (v n) (A n) (κ n))
    (s : Alarm.Schedule v)
    (hd : Changes v (ticket H) s.a s.pos (siteRaw W φ v s.left s.right))
    (hm : Marks v (ticket H) J) : Settled hr A H J := by
  obtain ⟨b,hb⟩ := s.purchased hr hl a.matrices hd hm
  exact ⟨s.target,_,b,raw_exterior hH hl a hr hk hs s.left s.right,hb⟩

theorem later_settled (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W φ (v n) (A n) (κ n))
    (hmv : MovingProbes m) (hlm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (step : ∀ n, (v n).Retained) (ha : Anchors W φ L B step)
    (s : Alarm.Schedule v)
    (hd : Changes v (ticket H) s.a s.pos (s.cutReading step))
    (hm : Marks v (ticket H) J) : Settled hr A H J := by
  obtain ⟨b,hb⟩ := s.purchased hr hl a.matrices hd hm
  have hc : MassData step := ha.mass hr hl a.near (by intro n; rw [a.symbol]; rfl) a.clock
  let e := s.signs step (Faults.empty v M)
  exact ⟨s.target,_,b,later_exterior e hr hmv hl hlm hp hc hH hk hs,hb⟩

theorem Settled.impossible {hr : ∀ n, (v n).p.Origin W φ L B} (d : Settled hr A H J)
    (hl : Tendsto (length v) atTop atTop) (hk : Tendsto κ atTop (𝓝 0))
    (ht : ∀ n, Trial W φ (v n) (A n) (κ n) (κ n) H)
    (a : Reference v) (hH : 0 ≤ H) (hc : Clipping W φ H B) (u : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) : False := by
  obtain ⟨_,_,b,hx,he⟩ := d
  have hu : Occupied (supply P) (length v) κ H A (fun n => (v n).site.relaxed) :=
    ⟨hl,hk,fun n => (ht n).2.2.1,fun n => (ht n).2.2.2⟩
  exact hu.masked_impossible (fun _ => Set.Subset.rfl) hH a hr (fun n => (ht n).1)
    hc u hx (cheap_ticket b) he hT hh hj hJ

end Critical.Shield.Alarm.OffBall

