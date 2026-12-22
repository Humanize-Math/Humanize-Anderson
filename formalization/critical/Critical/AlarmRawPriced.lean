import Critical.AlarmRawBranch

/-! Initial branch of the exponential deviation estimate, with the
actual product law and a countable dense family of compact probes. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {K : ℕ} {M J : ℝ}

theorem Start.priced (b : Start W φ L B v K)
    (u : Family m) (r : Reference v)
    (hl : Tendsto (length v) atTop atTop) (hm : Tendsto (margin v) atTop (𝓝 M))
    (hM : 0 < M) (hs : ∀ n, (v n).Trusted) (hx : ∀ n, (v n).site.microscopic)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J)
    (hJ : 8*(10*q.setup.δ)*J < 1/100) : Priced v := by
  obtain ⟨k⟩ := exists_list
  have hr (n) := (b.regular n).origin
  let y : Faults v M := ⟨fun _ _ => ∅,fun _ =>
    ⟨rate M+1,lt_add_one _,.of_forall fun _ => (measure_empty).trans_le bot_le⟩⟩
  have hh := b.identified hr hl r.matrices k y.bad J
  obtain ⟨c,hc⟩ := (hh.identified hT hl r.matrices).equations (b := y) u r.matrices hl hm hs
  have hv := limit_strength (v := observations v) hl (fun n => (v n).inside)
    (fun n => ((v n).p.r.pos 0).trans_eq (v n).p.r.start) (.of_forall hx) hm hM r.G r.near r.clock
  let ω := Classical.choice (Measure.nonempty_of_neZero (law P : Measure (Space Ω)))
  let w n := (v n).site.window ω
  have hp : Tendsto (fun n => (w n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hl (fun n => (hr n).high)
  let d := rawProjections φ (Seed.copy W 0) (fun n => (v n).p.i) hl hm hM hv
    k.test (k.ψ w) (k.size hp) c.bad c.negligible
  have he : d.X = k.X W φ v := rfl
  rw [← he] at hc
  exact Equations.estimate (b := v) d hc
    (fun n z => (hr n).reflects _ z ((v n).p.r.pos _)) hT hH hj hJ

end Direct
end Critical.Shield.Alarm
