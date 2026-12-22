import Critical.RollingFirst
import Critical.RollingPhase

/-! A measurement on a fixed strip. Its length argument is allowed
to vary on an open neighborhood of the strip. The cap, the end of
the strip and the frozen anchor are not part of this argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {x : State} {j : ℕ}

theorem Sync.first_read {b : Course (Space Ω) m}
    (h : Sync a b) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hf : Face b y j) (ha : y ≤ a.r.logPoint a.r.k) :
    Face b y (b.r.firstFace y) ∧
    phaseAt W a (a.r.firstFace y) y = phaseAt W b (b.r.firstFace y) y := by
  have hx := (b.r.logPoint_mono (Nat.zero_le _)).trans hf.inside.1
  have hy := hf.inside.2.trans (b.r.log_terminal _)
  obtain ⟨he,hp⟩ := b.r.first_match a.r h.start.symm hx hy ha
  obtain ⟨hk,ht⟩ := b.r.first_spec hx hy
  refine ⟨⟨hk,ht⟩,?_⟩
  rw [← he,phaseAt,phaseAt,h.symbol,h.phase _ (fun l hl => (hp l hl).symm)]

namespace Gauge
variable (s : Gauge W φ m B N)

def fixedCourse (hM : 0 < M) (x : State) : Course (Space Ω) m :=
  let p := record hM x
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let a := Readout.reference p
  let f := m.rule W s.grid a ⌊N⌋₊
  ⟨p.i,p.i.y*Real.sqrt p.G.det/p.i.length-1,N,_,s.grid,a,
    fun j => (((f.flow s.grid s.rolling_good.2.1.1 d).layer d j).start)⟩

open Classical in
def meter (M : ℝ) (x : State) (y : ℝ) : ℝ :=
  if h : 0 < M then phaseAt W (s.fixedCourse h x) (s.grid.firstFace y) y else 0

theorem fixed_rolling (hl : N ≤ M) :
    s.fixedCourse (s.pos.trans_le hl) x = s.rolling M x := by
  have he {u : ℝ} (h : 0 < u) (hu : u = M) :
      s.fixedCourse (s.pos.trans_le hl) x = s.fixedCourse h x := by
    subst u
    rfl
  exact he _ (max_eq_right hl)

theorem meter_read (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hf : Face (v.sample x) y j) (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) :
    Face (v.sample x) y ((v.sample x).r.firstFace y) ∧
      s.meter M x y = v.read x ((v.sample x).r.firstFace y) y := by
  have ha : y ≤ (s.rolling M x).r.logPoint (s.rolling M x).r.k := by
    have hh := hf.inside.2.trans ((v.sample x).r.log_terminal _)
    rw [final_radius] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le))
  obtain ⟨h,h'⟩ := Sync.first_read (s.rolling_sync v x hl he) W hf ha
  refine ⟨h,?_⟩
  rw [v.read_phase h (principal v.pos x hx v.large),meter,dif_pos (s.pos.trans_le hl),s.fixed_rolling hl]
  exact h'

end Gauge
end Critical.Shield.Method.Vary
