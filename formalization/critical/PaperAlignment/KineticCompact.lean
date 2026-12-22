import PaperAlignment.KineticMarks
import Critical.AlarmMaskEvidence

/-! The earlier resolvent and its frozen-time reserve with moving principal part. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingMasksBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) (x : Series v z)

variable (hr : ∀ n, (v n).p.Origin W φ L B)
    (hg : CubeMatrices F v) (a : TestingScale (windows v z))

include hr hg a

theorem compact_series (d : ℕ) (f : EuclideanRealL2) {s : ℕ → ℝ} {σ : ℝ}
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(v n).time) atTop (𝓝 σ)) :
    Tendsto (fun n => (v n).time • Screen.corr (v n).p.a (s n) ((x.track n).u d f) -
      (windows v z n).view.adjoint (correction h hp (x.R d f))) atTop (𝓝 0) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hb (n) : ‖((x.track n).u d f:UnitTorusL2)‖ ≤ (10*q.setup.δ)⁻¹*‖f‖ :=
    ((x.track n).level d).output.le_of_opNorm_le
      (((x.track n).level d).output_bound hd ((x.track n).prior d)) f
  have hx : Tight (windows v z) (fun n => ((x.track n).u d f:UnitTorusL2)) (x.R d f) := by
    refine ⟨a.period,⟨_,(norm_nonneg _).trans (hb 0),fun n => ?_⟩,
      fun n => (x.track n).u_real (hr n) d f,fun g => (x.limits d).weak g f,
      fun _ => x.tight hr (small_radius a) f d⟩
    exact (@chart_le (windows v z n).z (windows v z n).L ⟨(windows v z n).lpos⟩ _).trans (hb n)
  obtain ⟨G,hG,hn,ha⟩ := hg
  exact hx.strong h hG hn ha hs hp ht

end Critical.Modes.Anisotropic
