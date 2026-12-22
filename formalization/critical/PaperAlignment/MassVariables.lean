import PaperAlignment.PaperParameters

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance massVariablesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P

open Trajectory.Chart (entries)
variable {M D : KineticMatrix} {c g Q : ℝ} {i : Cutoff}


open Method.Vary.Gauge
variable {θ R : ℝ}

/-- The coordinates of z are the physical terminal mean, q and the ten entries of G-I. -/
def massArgument (z : State) : State := (0,Real.sqrt z.2.1,z.2.2)

def massDomain (β L R θ : ℝ) : Set State := {z |
  0 < z.2.1 ∧ |yPaper (G z) z.2.1/L - 1| ≤ 2*β/1000 ∧
  matrixCube (G z) (1/Real.sqrt L) ∧ |z.1| ≤ θ*R*z.2.1}

def physicalClock (z : State) := 2*Real.pi^2 / z.2.1 * Real.sqrt (G z).det

theorem physicalClock_eq (z : State) : physicalClock z = yPaper (G z) z.2.1 := by
  unfold physicalClock yPaper dPaper
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem argument_eq (z : State) (hz : 0 < z.2.1) :
    (massArgument z).2.1^2 = z.2.1 ∧
    kinetic (massArgument z) = kinetic z ∧ G (massArgument z) = G z ∧
    clock (massArgument z) = physicalClock z := by
  have he : (massArgument z).2.1^2 = z.2.1 := Real.sq_sqrt hz.le
  exact ⟨he,rfl,rfl,by rw [clock,he]; rfl⟩

theorem within_mass {z : State} (h : z ∈ massDomain β L R θ) :
    CouplingMatrix β L (massArgument z) ∧ |z.1| ≤ θ*R*(massArgument z).2.1^2 := by
  obtain ⟨hz,hc,hg,ha⟩ := h
  obtain ⟨he,hk,hm,hy⟩ := argument_eq z hz
  rw [CouplingMatrix,hy,physicalClock_eq,kinetic_cube_iff,hm,he]
  exact ⟨⟨Real.sqrt_pos.mpr hz,hc,hg⟩,ha⟩

theorem physicalClock_smooth {z : State} (hz : 0 < z.2.1) (hm : 0 < (G z).det) :
    ContDiffAt ℝ 1 physicalClock z := by
  have h (a b : Fin 4) : ContDiffAt ℝ 1 (fun w : State => G w a b) z := by
    simp only [G,Matrix.of_apply]
    exact contDiffAt_const.add
      ((ContinuousLinearMap.proj (Trajectory.Body.index a b) :
        Critical.Lifts.MatrixData →L[ℝ] ℝ).contDiff.contDiffAt.comp _
        (contDiffAt_snd.comp _ contDiffAt_snd))
  have hd : ContDiffAt ℝ 1 (fun w : State => (G w).det) z := by
    simp_rw [Matrix.det_apply',Fin.prod_univ_four]
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.mul ((((h _ _).mul (h _ _)).mul (h _ _)).mul (h _ _))
  exact (contDiffAt_const.div (contDiffAt_fst.comp _ contDiffAt_snd) hz.ne').mul
    (hd.sqrt hm.ne')

theorem positive_det {z : State} (h : z ∈ massDomain β L R θ) (hb : β ≤ 1) (hL : 0 < L) :
    0 < (G z).det := by
  have hs := (within_mass h).1
  have hy : 0 < clock (massArgument z) :=
    lt_of_lt_of_le (by positivity) (Trajectory.Body.Link.clock_range hb hL hs.2.1).1
  rw [(argument_eq z h.1).2.2.2,physicalClock] at hy
  by_contra! h'
  rw [Real.sqrt_eq_zero_of_nonpos h',mul_zero] at hy
  exact lt_irrefl _ hy

end Critical.Shield.Prescribed
