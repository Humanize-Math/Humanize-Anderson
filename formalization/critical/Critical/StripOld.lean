import Critical.StripGauge
import Critical.RadialCompareTransfer

/-! The shorter observation uses the old terminal radius at the new
physical point. Its nominal length may exceed the current cutoff length. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

namespace Gauge
open MeanPath
variable (s : Gauge W φ m B N) (x : State) {L : ℝ}

theorem old_exists (hb : 2*β ≤ 1) (hl : N ≤ L) (hu : L ≤ 2*N) :
    Nonempty (Mesh q.setup L (micro (2+1) B (record s.pos x).i)) := by
  have he := s.start x
  have hp := q.setup.beta
  have hn : 1 ≤ L := by linarith only [s.large,hl]
  have h₀ := micro_bottom he.hl he.hb (he.bottom.trans hl)
    (show (record s.pos x).i.length ≤ 2*L by rw [record_length]; linarith)
  have h₁ := micro_top he.hl he.hb hb s.pos.le (record_length s.pos x).ge
  have h₂ : -2 * (2*β)*N ≤ -2*β*L := by
    linarith only [mul_le_mul_of_nonneg_left hu hp.le]
  obtain ⟨k,t,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    Seed.grid q.setup.ratio (micro_pos he.hl he.hb _) hp hn h₀
      (h₁.trans (Real.exp_le_exp.mpr h₂))
  exact ⟨⟨k,t,h₀,h₁,h₂,h₃,h₄,h₅,h₆.trans
    (mul_le_mul_of_nonneg_right q.setup.capacity (zero_le_one.trans hn))⟩⟩

def old (r : Mesh q.setup L (micro (2+1) B (record s.pos x).i)) : Course (Space Ω) m :=
  let p := record s.pos x
  Alarm.physical W φ m (2+1) B L p.i p.c (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
    (matrixCube_of_upper p.symm p.cube) (s.start x).good.2.1.1 r

theorem sync (r : Mesh q.setup L (micro (2+1) B (record s.pos x).i)) :
    Sync (s.sample x) (s.old x r) := by
  let p := record s.pos x
  let y := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  exact Sync.physical W φ m (2+1) B p.i p.c y y (matrixCube_of_upper p.symm p.cube)
    (s.start x).good.2.1.1 (s.mesh x) r

theorem old_terminal (r : Mesh q.setup L (micro (2+1) B (record s.pos x).i)) :
    (s.old x r).r.logPoint (s.old x r).r.k = -β*L :=
  final_radius (s.old x r)

end Gauge
end Critical.Shield.Method.Vary
