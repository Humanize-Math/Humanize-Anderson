import PaperAlignment.FormSampling

/-! Raw and retained rational projections of the physical sequence.
The value of M in their limiting variance is independent of the
observation price H. Joint stationarity transfers each family. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout OffBall Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {X : ℕ → Space Ω → ℕ → ℝ} {E : ℕ → Set (Space Ω)}
  {F : ℕ → EuclideanRealL2} {H M p : ℝ}

namespace Schedule

theorem raw_rows (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (r : Reference v)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (hi : ∀ n, (v n).site.microscopic) (s : Schedule v) :
    ProjectionRows v s.target (siteRaw W φ v s.left s.right) M := by
  let f := s.left
  let g := s.right
  let b := Faults.empty v M
  have hv := limit_strength (v := observations v) hl (fun n => (v n).inside)
    (fun n => ((v n).p.r.pos 0).trans_eq (v n).p.r.start) (.of_forall hi) hm hp r.G r.near r.clock
  let d := rawHeatProjections φ (Seed.copy W 0) (fun n => (v n).p.i) hl hm hp hv
    f g (fun n => (v n).radius_pos) (Visit.period hl (fun n => (hr n).high)) b.bad b.negligible
  let d' := d.translate (siteRaw W φ v f g) (raw_shifted W φ v f g) b.bad b.negligible
  exact Projections.rows (v := v) d'

theorem cut_rows (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (r : Reference v)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (hmv : MovingProbes m) (step : ∀ n, (v n).Retained)
    (h : Anchors W φ L B step) (s : Schedule v) :
    ProjectionRows v s.target (s.cutReading step) M := by
  let b := Faults.empty v M
  let e := s.signs step b
  have ha : MassData step := h.mass hr hl r.near (by intro n; rw [r.symbol]; rfl) r.clock
  let d := e.statistics_mass hr hmv hl hm hp ha
  let d' := d.translate e.siteX (e.shifted hr hmv) b.bad b.negligible
  exact Projections.rows (v := v) d'

end Schedule
end Critical.Shield.Alarm