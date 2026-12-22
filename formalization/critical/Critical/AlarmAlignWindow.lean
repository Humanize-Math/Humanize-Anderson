import Critical.AlarmAlignChart
import Critical.AlarmAlignMass
import Critical.AlarmAlignPrice
import Critical.AlarmAlignBody
import Critical.AlarmAlignGrid
import Critical.AlarmMountAround

/-! Continuation on the complete record curve at a single observation
radius. In particular no non-degeneracy of the vertical line segment
is assumed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {v : Trajectory.Chart} {d : Readout.LocalPlan (v.rate/2)} {R A : ℝ}
    {q : Plan d.s.β} {m : Method q.setup}
    {mesh : v.RadialChoice d B q} {s : Gauge W φ m B (Critical.scale j)}

private theorem to_record (hl : v.L = 2) (z : Record.Box) (h : s.Agrees mesh)
    (hn : 1/Real.sqrt (Critical.scale j) ≤ d.s.β/256)
    (hs : Trajectory.Body.Safe d.s.β J (Critical.scale j) (state j z)) :
    let p := v.point j z
    s.mark (state j z) = v.physicalMean φ W d B q m mesh j p.i p.G p.c := by
  intro p
  have hc : p.c = (z.point j 2 (by norm_num)).c :=
    congrArg (fun L => (z.1:ℝ)*(L*Real.exp (2*Critical.scale j))) hl
  have he := mark_physical v d mesh s hl hn hs (h _)
  dsimp only at he
  rw [state_record] at he
  rw [hc]
  exact he

private theorem to_point {L : ℝ} (hl : L = 2) (z : Record.Box) (hL : 0 ≤ L)
    (he : Half.Small P (2*R) (s.sample (state j z))) :
    Half.Around m W φ (2*R) B (z.point j L hL) := by
  subst L
  have ho := s.one he rfl (scale_pos j)
  dsimp only at ho
  rw [state_record] at ho
  exact ho.around _ _ (Half.Related.refl _)

private theorem record_corridor (x : State) :
    Record.Corridor (Critical.scale j) (s.sample x).i := (record s.pos x).size

private theorem measurements (hl : v.L = 2) (z y : Record.Box) (h : s.Agrees mesh)
    (hn : 1/Real.sqrt (Critical.scale j) ≤ d.s.β/256)
    (hz : Trajectory.Body.Safe d.s.β (J+1) (Critical.scale j) (state j z))
    (hy : Trajectory.Body.Safe d.s.β J (Critical.scale j) (state j y))
    (ha : let p := v.point j z
          let u := v.point j y
          let F := v.physicalMean φ W d B q m mesh j
          |F p.i p.G p.c - F u.i u.G u.c| ≤ A) :
    |s.mark (state j z) - s.mark (state j y)| ≤ A :=
  (congrArg abs (congrArg₂ (· - ·)
    (to_record hl z h hn hz) (to_record hl y h hn hy))).trans_le ha

theorem Works.window (h : s.Works (J+1) R)
    (hj : massPrice φ B R < J) (he : 2*(φ.radius+3) < Real.exp (Critical.scale j))
    (hl : v.L = 2) (hn : 1/Real.sqrt (Critical.scale j) ≤ d.s.β/256)
    (hgrid : s.Agrees mesh)
    (hA : ∀ {i : Cutoff}, Record.Corridor (Critical.scale j) i →
      ∀ a : ℝ, |a| ≤ A → Real.exp (-d.s.β*Critical.scale j)^2 * |a| ≤ R/4*i.variance)
    (z : ℝ → Record.Box)
    (hf : ContinuousOn (fun t => state j (z t)) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1,
      let p := v.point j (z t)
      |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*d.s.β/1000 ∧
        matrixCube p.G (1/Real.sqrt p.i.length))
    (hs : Trajectory.Body.Safe d.s.β J (Critical.scale j) (state j (z 0)))
    (h₀ : s.AtBase R (state j (z 0)))
    (hm : ∀ t ∈ Icc (0:ℝ) 1,
      let p := v.point j (z t)
      let y := v.point j (z 0)
      let F := v.physicalMean φ W d B q m mesh j
      |F p.i p.G p.c - F y.i y.G y.c| ≤ A) :
    Half.Around m W φ (2*R) B (v.point j (z 1)) := by
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) :=
    state_window (j := j) (β := d.s.β) (z t) (hz t ht).1 (hz t ht).2
  refine to_point (s := s) hl (z 1) v.hL
    (h.extend_free (f := fun t => state j (z t)) hj he hf (fun t _ => state_inside j (z t))
    (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2) hs h₀ ?_)
  intro t ht hs'
  exact hA (record_corridor (s := s) (state j (z t))) _
    (measurements hl (z t) (z 0) hgrid hn hs' hs (hm t ht))

end Gauge
end Critical.Shield.Method.Vary

