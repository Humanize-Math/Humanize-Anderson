import Critical.TransitCloudCost
import Critical.TransitCloudReplay
import Critical.TransitEndVacancy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Alarm.OffBall Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

private theorem mesh_mask {t u n : ℝ} (r : Mesh q.setup A t) (r' : Mesh q.setup A u)
    (ht : r.t = r'.t) (hk : r.k = r'.k)
    (a : RealAxis.HeatSymbol) (hn : 0 < n) (d : Sample (Space Ω)) (l : ℕ) (z : Space Ω) :
    ((m.rule W r a n).paint r hn d).m l z =
    m.amplitude W r' a n l ((((m.rule W r' a n).flow r' hn d).layer d l).start) z := by
  have he : t = u := by rw [← r.start, ← r'.start, ht]
  subst u
  have e : r = r' := by
    cases r
    cases r'
    simp only at ht hk
    cases ht
    cases hk
    rfl
  subst r'
  rw [Rule.equation]
  rfl

private def chart_mask (s : Gauge W φ m B A)
    {M n : ℝ} (hM : 0 < M) (hn : 0 < n) (x : State) (l : ℕ) (z : ℕ → Ω) :=
  let p := record hM x
  let a := Readout.reference p
  let d := original W φ p.i B p.c p.kinetic
  let f := m.rule W s.grid a n
  m.amplitude W s.grid a n l (((f.flow s.grid hn d).layer d l).start) (restore W z)

private theorem chart_mask_same (s : Gauge W φ m B A)
    {M n : ℝ} (hM : 0 < M) (hn : 0 < n) (x : State) (l : ℕ) (z : ℕ → Ω)
    (he : M = A) (hf : n = (⌊A⌋₊:ℝ)) :
    chart_mask s hM hn x l z = chart_mask s s.pos s.rolling_good.2.1.1 x l z := by
  subst M n
  rfl


private theorem mixed_mask {i : Cutoff} {L u n : ℝ} (r : Mesh q.setup A (micro L B i))
    (r' : Mesh q.setup A u) (ht : r.t = r'.t) (hk : r.k = r'.k)
    (a : RealAxis.HeatSymbol) (hn : 0 < n) (d : Kinetic) (c : ℝ) (l : ℕ) (z : ℕ → Ω) :
    m.masksAt W φ i r d a hn c (restore W z) l =
    m.amplitude W r' a n l
      ((((m.rule W r' a n).flow r' hn (original W φ i B c d)).layer
      (original W φ i B c d) l).start) (restore W z) := by
  unfold masksAt decisionAt
  exact mesh_mask (m := m) (W := W) r r' ht hk a hn (original W φ i B c d) l (restore W z)

private theorem mask_view {w : Input} (s : Gauge W φ m B A)
    (g : s.Room w) (z : ℕ → Ω) (l : ℕ) :
    chart_mask s g.pos s.rolling_good.2.1.1 w.2.1 l z = g.mask l z := by
  unfold chart_mask Room.mask Room.stage Room.symbol Room.data fixedCourse original
  rfl


private theorem mask_rounded {M n : ℝ} (s : Gauge W φ m B A)
    (hM : 0 < M) (hn : 0 < n) (x : State)
    (r : Mesh q.setup A (micro (2+1) B (record hM x).i))
    (ht : r.t = s.grid.t) (hk : r.k = s.grid.k) (z : ℕ → Ω) (l : ℕ) :
    let p := record hM x
    m.masksAt W φ p.i r p.kinetic (Readout.reference p)
      hn p.c (restore W z) l = chart_mask s hM hn x l z := by
  intro p
  unfold chart_mask
  exact mixed_mask (m := m) (W := W) (φ := φ) (n := n)
    (i := p.i) (L := 2+1) (B := B) r s.grid ht hk
    (Readout.reference p) hn p.kinetic p.c l z


theorem coupled_mask {n : ℝ} (s : Gauge W φ m B A) (hn : 0 < n) (he : n = (⌊A⌋₊:ℝ))
    {w : Input} (g : s.Room w) (hg : -w.1 = A)
    (r : Mesh q.setup A (micro (2+1) B (record s.pos w.2.1).i))
    (ht : r.t = s.grid.t) (hk : r.k = s.grid.k) (z : ℕ → Ω) (l : ℕ) :
    let p := record s.pos w.2.1
    m.masksAt W φ p.i r p.kinetic (Readout.reference p)
      hn p.c (restore W z) l = g.mask l z := by
  have h₀ := mask_rounded s s.pos hn w.2.1 r ht hk z l
  have h₁ := chart_mask_same s s.pos hn w.2.1 l z rfl he
  have h₂ := chart_mask_same s g.pos s.rolling_good.2.1.1 w.2.1 l z hg rfl
  exact h₀.trans (h₁.trans (h₂.symm.trans (mask_view s g z l)))

end Gauge
end Critical.Shield.Method.Vary
