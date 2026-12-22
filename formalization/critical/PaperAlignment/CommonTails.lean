import PaperAlignment.CommonChoice
import Critical.SpatialRecord
import Critical.ContactBridgeCutoff
import Critical.ContactQuarterDecay

/-! Off-diagonal estimates on the physical strip, including both
one-sided choices at integer boundaries. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open RealAxis

def PreparedEntry (y : Contact (Space Ω) β) (t : ℝ) : Prop :=
  ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)), y.a = matrixHeat G hG ∧
    y.S = Real.exp t^2 ∧ ∀ z, Decay.Prepared (y.b.V z) (Real.exp t) heatCost

theorem StripChoice.prepared (h : StripChoice W φ m B M x a)
    (hx : Trajectory.Body.Safe β J M x)
    (hf : Face a t i) (hy : Solution a i t y) : PreparedEntry y t := by
  have ht : y.S = Real.exp t^2 := by rw [←hy.time]; rfl
  rcases h with ⟨s,rfl⟩|⟨N,s,he,rfl⟩
  · have hr := s.valid hx
    obtain ⟨G,hG,_,ha⟩ := hr.origin.represent i
    refine ⟨G,hG,hy.symbol.trans ha,ht,fun z => ?_⟩
    rw [hy.phase]
    exact Spatial.prepared hr.origin z hf.bound (Real.exp_pos _)
      ((div_le_self ((s.sample x).r.pos _).le
        (one_le_pow₀ (actual_schedule s x).one)).trans (Spatial.face_times hf).1)
  let p := s.rollingPoint M x
  have hn := s.rolling_good.2.1.1
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let f := (m.rule W s.grid (Readout.reference p) ⌊N⌋₊).paint s.grid hn d
  refine ⟨p.G,matrixCube_of_upper p.symm p.cube,hy.symbol,ht,fun z => ?_⟩
  rw [hy.phase]
  have hl := (Nat.lt_floor_add_one N).le.trans_eq he.symm
  intro ψ k g hg
  exact Spatial.prepare (q := q) f s.grid hn d z hf.bound s.width.loss (Real.exp_pos _)
    ((div_le_self (s.grid.pos _).le (one_le_pow₀ (rolling_schedule s x hl he.le).one)).trans
      (Spatial.face_times hf).1) (Decay.initial φ (Seed.copy W 0) B p.i p.c _ z (Real.exp t)) g hg

end Critical.Shield.Reset
