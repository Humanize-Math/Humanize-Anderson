import Critical.TransitLevelSync
import Critical.AlarmBridgeLevel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelRouteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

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



variable {D' ζ V E : ℝ}

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

structure LevelPath (g : Gauge W φ m.half B (scale (j+1)))
    (J R T : ℝ) (w y : Record.Box) (x u : ℝ) (f : ℝ → ℝ) : Prop where
  lip : ∃ H : ℝ≥0, LipschitzWith H f
  initial : f 0 = x
  price : |u| ≤ (3/2)*R
  inside : ∀ t ∈ Icc (0:ℝ) 1,
    f t ∈ Ioo (low (scale (j+1)) T) (high (scale (j+1)) T)
  safe : ∀ t ∈ Icc (0:ℝ) 1,
    Trajectory.Body.Safe (β/2) J (scale (j+1)) (curve (j+1) w y (t,f t))
  level : ∀ t ∈ Icc (0:ℝ) 1,
    Interior (g.sample (curve (j+1) w y (t,f t))) P (2*R) u
  margin : ∀ t ∈ Icc (0:ℝ) 1,
    BelowLevel (g.sample (curve (j+1) w y (t,f t))) P ((3/2)*R)

theorem transport_level (g₀ : Gauge W φ m.half B (scale (j+1)))
    (h : ∀ g : Gauge W φ m.half B (scale (j+1)), g.Transverse J (2*R) A D₀ T)
    (a : Ends (β/2) D₀ (j+1) w y)
    (hx : c ∈ Icc (low (scale (j+1)) T) (high (scale (j+1)) T))
    (hw : LiftPoint W φ m B R j (w.point (j+1) 2 (by norm_num)) c)
    (hy : 0 < (⌊(y.point (j+1) 2 (by norm_num)).i.length⌋₊:ℝ)) :
    ∃ (g : Gauge W φ m.half B (scale (j+1))) (u : ℝ) (f : ℝ → ℝ),
      g.LevelPath J R T w y c u f ∧
        LiftPoint W φ m B R j (y.point (j+1) 2 (by norm_num)) (f 1) := by
  have d := (h g₀).1
  have hr : 0 < R := by linarith only [d.ridge.positive]
  have hs := a.safe d.range d.small d.positive d.inside
  have hn := scale_pos (j+1)
  have hl : 0 < Record.Box.clock (j+1) w :=
    lt_of_lt_of_le (by positivity) (clock_range d.small hn a.left).1
  have hu : 0 < Record.Box.clock (j+1) y :=
    lt_of_lt_of_le (by positivity) (clock_range d.small hn a.right).1
  have he : curve (j+1) w y (0,c) = massFibre (j+1) w c := curve_left hl
  have hw' := hs (0,c) ⟨left_mem_Icc.mpr zero_le_one,hx⟩
  rw [he] at hw'
  obtain ⟨g,hg,hend⟩ := synchronize g₀ hr hw' hw (y:=y) hy
  rw [← he] at hg
  have e := (h g).1.ridge
  let u := g.stopped (2*R) A (curve (j+1) w y (0,c))
  have hv : |u| ≤ (3/2)*R :=
    hg.read (by linarith only [hr]) (by linarith only [e.gap,hr])
  obtain ⟨f,hf,h₀,hh⟩ := (h g).level a
    (hv.trans_lt (by linarith only [hr])) hx rfl
  have hsafe (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    hs (t,f t) ⟨ht,Ioo_subset_Icc_self (hh t ht).1⟩
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      BelowLevel (g.sample (curve (j+1) w y (t,f t))) P ((3/2)*R) := by
    refine below_level_of_read (g.valid (hsafe t ht)) hr e.gap (e.radial _ (hsafe t ht)) ?_
    exact ((congrArg abs (hh t ht).2.2).le.trans hv)
  refine ⟨g,u,f,⟨hf,h₀,hv,fun t ht => (hh t ht).1,hsafe,fun t ht => (hh t ht).2.1,hb⟩,?_⟩
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hm := hb 1 ht
  rw [show curve (j+1) w y (1,f 1) = massFibre (j+1) y (f 1) from curve_right hu] at hm
  exact hend (f 1) (hsafe 1 ht).mass hm

end Gauge
end Critical.Shield.Method.Vary
