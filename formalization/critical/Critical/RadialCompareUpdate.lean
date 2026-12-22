import Critical.RadialCompareClock
import Critical.RadialPhysical

/-! A complete stage, including the actual auxiliary field and the
masks, is independent of the final time of the schedule. The heat
symbol is not required to agree with the kinetic operator. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 110000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B L J τ : ℝ} {q : Plan β} {m : Method q.setup}
  {a b : Course (Space Ω) m} {i j : ℕ} {u x y R A : ℝ}


namespace Sync
open VaryMass

variable {s : Setup β}
  {n : ℝ} (hn : 0 < n) (h : RealAxis.HeatSymbol) (d : Sample (Space Ω))

def decision (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (h : RealAxis.HeatSymbol) (j : ℕ) {t : ℝ} (ht : 0 < t)
    (n : ℝ) (b : Sample (Space Ω)) :=
  let w := Real.sqrt t
  (Frozen.guarded (m.probes w) b h (sensorRef s h) ht (m.width.B*w) (m.C*n*w) m.H (10*s.δ)).mask m.d
    (Real.sqrt_pos.mpr ht) (fun z : Space Ω => aux m.d.φ W j n w z.1)

def heat {t n : ℝ} (ht : 0 < t) (hn : 0 < n) :=
  Screen.CutHeat.operator (div_pos ht (sq_pos_of_pos hn)) (χ_measurable t) (χ_range t)

theorem update (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (r : Mesh s N τ) (j : ℕ) (z : Space Ω) :
    let b := VaryMass.phase r hn (m.rule W r h n) d
    (b (j+1)).V z = (b j).V z + Screen.correction s.M (r.t (j+1)) (heat (r.pos (j+1)) hn)
      (Screen.multiplication (decision W m h j (r.pos (j+1)) n (b j) z)) := by
  intro b
  have he := (m.rule W r h n).change r hn d j z
  let l := ((m.rule W r h n).flow r hn d).layer d j
  have ht : l.Φ = heat (r.pos (j+1)) hn := rfl
  change (b j).V z + Screen.correction s.M (r.t (j+1)) l.Φ (l.full z).K = _
  rw [ht]
  exact congrArg (fun T => (b j).V z + Screen.correction s.M (r.t (j+1))
    (heat (r.pos (j+1)) hn) T) he

def rawDecision (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (h : RealAxis.HeatSymbol) (j : ℕ) {t : ℝ} (ht : 0 < t)
    (n : ℝ) (b : Sample (Space Ω)) :=
  let w := Real.sqrt t
  ((m.probes w).choice b h ht (m.width.B*w) (m.C*n*w) m.H (10*s.δ)).mask m.d
    (Real.sqrt_pos.mpr ht) (fun z : Space Ω => aux m.d.φ W j n w z.1)

theorem rawUpdate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method s) (r : Mesh s N τ) (j : ℕ) (z : Space Ω) :
    let b := VaryMass.phase r hn (m.rawRule W r h n) d
    (b (j+1)).V z = (b j).V z + Screen.correction s.M (r.t (j+1)) (heat (r.pos (j+1)) hn)
      (Screen.multiplication (rawDecision W m h j (r.pos (j+1)) n (b j) z)) := by
  intro b
  have he := (m.rawRule W r h n).change r hn d j z
  let l := ((m.rawRule W r h n).flow r hn d).layer d j
  have ht : l.Φ = heat (r.pos (j+1)) hn := rfl
  change (b j).V z + Screen.correction s.M (r.t (j+1)) l.Φ (l.full z).K = _
  rw [ht]
  exact congrArg (fun T => (b j).V z + Screen.correction s.M (r.t (j+1))
    (heat (r.pos (j+1)) hn) T) he

end Sync

end Critical.Shield.Method.MeanPath
