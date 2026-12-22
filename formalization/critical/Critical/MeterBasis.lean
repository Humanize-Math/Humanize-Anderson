import Critical.MeterDomain

/-! Spectral and clipping estimates on both sides of each measured
site. The final inverse uses the identity screen in all comparisons. -/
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

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

include h in
theorem pos : 0 < -w.1 := zero_lt_one.trans_le h.lo

def data := record h.pos w.2.1

def source := Seed.sample φ (Seed.copy W 0) B h.data.i h.data.c h.data.kinetic

def stage (j : ℕ) := (s.fixedCourse h.pos w.2.1).pre j

theorem cube : matrixCube h.data.G (1/8) := matrixCube_of_upper h.data.symm h.data.cube

theorem standard : Principal h.data.kinetic := by
  apply recorded_principal
  rw [data,(values h.pos w.2.1 h.inside).2.2]
  exact Trajectory.Body.cube _ (h.principal.trans (by linarith only [q.short]))

theorem near : Screen.Near (Readout.reference h.data) β := by
  apply matrixHeat_near h.cube q.beta
  rw [data,(values h.pos w.2.1 h.inside).2.2]
  exact Trajectory.Body.cube _ h.principal

theorem clipped (z : Space Ω) : s.startTime*‖h.source.V z‖ ≤ 1/8 := by
  have hh := Seed.size φ (Seed.copy W 0) (s.start 0).hb h.data.i h.data.c h.data.kinetic z
  apply (mul_le_mul_of_nonneg_left hh s.startTime_pos.le).trans
  rw [data,(values h.pos w.2.1 h.inside).1,div_eq_mul_inv,← one_div,Seed.inv_sq,
    record_length]
  exact h.clip

theorem bounded (hj : j ≤ s.grid.k) (z : Space Ω) :
    ‖(h.stage j).V z‖ ≤ q.setup.potential/s.startTime := by
  let hn := s.rolling_good.2.1.1
  let f := (m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).flow s.grid hn h.source
  let r := f.run h.source z h.standard (h.clipped z) s.rolling_good
    (m.geometry W s.grid h.cube hn h.source s.width rfl
      (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _) z)
  exact Alarm.amplitude r j hj

theorem lower (hj : j ≤ s.grid.k) (z : Space Ω) (t : ℝ)
    (ht : s.grid.t j ≤ t) (ht' : t ≤ (1+10*q.setup.δ/2)*s.grid.t j) :
    Screen.Lower (matrixHeat h.data.G h.cube) (Screen.form ((h.stage j).A z))
      t (10*q.setup.δ) :=
  m.gap W s.grid h.cube s.rolling_good.2.1.1 h.source s.width s.rolling_good rfl h.standard
    (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _) z (h.clipped z)
    j hj t ht ht'

theorem stages (hj : j ≤ s.grid.k) (z : Space Ω) (k : ℕ) (hk : k < j) :
    ‖(h.stage k).V z‖ ≤ q.setup.potential/s.startTime ∧
      Screen.Lower (matrixHeat h.data.G h.cube) (Screen.form ((h.stage k).A z))
        (s.grid.t (k+1)) (10*q.setup.δ) := by
  have hi := hk.trans_le hj
  exact ⟨h.bounded hi.le z,h.lower hi.le z _ (s.grid.step k hi).1 (s.grid.drift k hi).2⟩

theorem kinetic_stage (j : ℕ) :
    (h.stage j).ref.D = (matrixKinetic h.data.G h.cube).D :=
  congrArg Modes.Kinetic.D ((m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).principal
    s.grid s.rolling_good.2.1.1 h.source j)

private theorem compare_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
    (h : Screen.Lower a (Screen.form A) (time s) δ) (hd : β ≤ δ)
    (v : UnitTorusDomain) :
    β*‖(v:UnitTorusL2)‖^2 ≤
      time s * (⟪a.screened s A v,(v:UnitTorusL2)⟫_ℂ).re := by
  have he : Screen.corr a (time s) = a.L s := by
    rw [time,Screen.corr_radius a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl := h v
  rw [Screen.level,he,Screen.form,Screen.mass] at hl
  rw [screened_apply,inner_add_left,Complex.add_re]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [← div_le_iff₀' (time_pos s),mul_div_right_comm]
  exact hl

def contact (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) : Contact (ℕ → Ω) β where
  s := -y
  b := restrictSample (restore_measurable W) (h.stage j)
  a := Readout.reference h.data
  principal := (h.kinetic_stage j).trans (matrixKinetic_eq_heat h.cube)
  pos := q.beta
  gap z := compare_gap (h.lower hj (restore W z) _ (s.grid.onArc hj hy).before
    (s.grid.onArc hj hy).after) s.step

theorem view_eq (hy : y ∈ s.grid.arc (s.grid.firstFace y))
    (hj : s.grid.firstFace y ≤ s.grid.k) :
    s.view y w =
      (h.contact hj hy).physicalMean (Seed.product P : Measure (ℕ → Ω)) := by
  rw [Gauge.view,Gauge.meter,dif_pos h.pos,phaseAt]
  exact (Realizes.mean (W := W) (d := Readout.reference h.data)
    (b := h.stage (s.grid.firstFace y)) (y := y) (β := β) (w := h.contact hj hy)
    ⟨rfl,rfl,rfl⟩).symm

end Gauge.Room
end Critical.Shield.Method.Vary
