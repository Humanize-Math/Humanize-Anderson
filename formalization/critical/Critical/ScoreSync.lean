import Critical.MeterSensorMargin
import Critical.ScoreVisits
import Critical.MeterMatch

/-! Each strict failure of a fixed measurement before its first face
is a missed low Rayleigh mode in the actual course. The two grids
share every mesh point needed by these tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open Alarm.Selection

private theorem matching_centers {w u : ℝ} (hw : 0 < w) (hu : 0 < u) (he : w = u)
    (i : Fin (Seed.cover hw).some.n) :
    ∃ k : Fin (Seed.cover hu).some.n, (Seed.cover hw).some.center i = (Seed.cover hu).some.center k := by
  subst u
  exact ⟨i,rfl⟩

namespace Room
variable (h : s.Room w)
  {v : Gauge W φ m B (-w.1)} {rates : Contact.Rates}

theorem sync_course (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊) :
    Sync (s.fixedCourse h.pos w.2.1) (v.sample w.2.1) := by
  rw [s.fixed_rolling hl]
  exact s.rolling_sync v _ hl he

theorem included (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (ht : ∀ l ≤ j+1, s.grid.t l = (v.sample w.2.1).r.t l)
    (hj : j < (v.sample w.2.1).r.k)
    (ho : ObservedRecord W φ q m 2 B J rates (v.sample w.2.1) j)
    (i : Fin (s.grid.tiles j).n) :
    ∃ r : Visit (law P : Measure (Space Ω)) (CourseRange W φ m 2 B),
      r.p = v.sample w.2.1 ∧ r.j = j ∧ h.localFailure j i ⊆ (row r).failures (Shield.Frozen.margin m.H) := by
  let a := v.sample w.2.1
  have hh : s.grid.t (j+1) = a.r.t (j+1) := ht _ le_rfl
  obtain ⟨k,hk⟩ := matching_centers (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (Real.sqrt_pos.mpr (a.r.pos (j+1))) (congrArg Real.sqrt hh) i
  have hc : (s.grid.tiles j).center i = (a.r.tiles j).center k := hk
  let r : Visit (law P : Measure (Space Ω)) (CourseRange W φ m 2 B) :=
    ⟨a,ho.1.origin,j,hj,k,fun p hp => (ho.2.1 p hp).safe⟩
  have hs := h.sync_course (v := v) hl he
  have hb : h.stage j = a.pre j := hs.phase j (fun l h => ht l (h.trans (Nat.le_succ j)))
  have ha : h.symbol = a.a := hs.symbol
  have hn : ⌊A⌋₊ = ⌊a.i.length⌋₊ := by rw [show a.i.length = -w.1 from v.at_length _,he]
  refine ⟨r,rfl,rfl,?_⟩
  rintro z ⟨x,hx,hf⟩
  rw [hc,hh] at hx
  have hs : Screen.Lower a.a (Screen.form ((a.pre j).A z)) (a.r.t (j+1)) (10*q.setup.δ) :=
    ((row r).spot z).gap
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  refine ⟨x,hx,?_⟩
  refine Frozen.compare_margin a.a hd q.setup.small (a.r.pos _) (a.pre j) hs
    (m.probes (Real.sqrt (a.r.t (j+1)))) ?_
  unfold failure at hf
  dsimp only at hf
  rw [← h.decision_pick,hh,hb,ha,hn] at hf
  exact hf

end Room
end Gauge
end Critical.Shield.Method.Vary
