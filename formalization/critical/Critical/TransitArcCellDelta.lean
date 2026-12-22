import Critical.TransitArcCellPair
import Critical.ResidualTest

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellDeltaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellDeltaTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R : ℝ} {a₀ b₀ : UnitTorus} {T₀ : Ω → Tape j}
open Shield.Method.Vary.Gauge

variable {N : ℝ} {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ} {Y : Ω → ℝ}


variable {S V W S' : Ω → Op} {d : ℝ}

def cellDiff (d : ℝ) (V W : Ω → Op) (z : Ω) : Op := (d:ℂ) • (V z - W z)

omit [MeasurableSpace Ω] in
theorem cell_sub (d : ℝ) (V W S S' : Ω → Op) (f g : H) (z : Ω) :
    localEntry (cellDiff d (cellForm V S V) (cellForm W S' W)) f g z =
    localEntry (cellForm (cellDiff d V W) S V) f g z +
    localEntry (cellForm W (cellDiff d S S') V) f g z +
    localEntry (cellForm W S' (cellDiff d V W)) f g z := by
  simp only [localEntry,cellDiff,cellForm,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,map_smul,map_sub,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal,inner_sub_right,inner_sub_left]
  ring

theorem cell_secant (hv : CellTest P V w A) (hu : CellTest P W w A)
    (hd : CellTest P (cellDiff d V W) w A)
    (hs : CellLink S B) (ht : CellLink S' B) (hc : CellLink (cellDiff d S S') C)
    (t : Op) (hf : ‖f‖ ≤ 16*w^2) (hg : ‖g‖ ≤ 16*w^2) :
    let U := fun z => S' z * W z
    let T := cellDiff d (cellForm V S V) (cellForm W S' W)
    RMS P (localEntry (fun z => T z - cellForm U (fun _ => t) U z) f g)
      (B*A+C*A+B*A+‖t‖*(B^2*A)) := by
  intro U T
  have he : localEntry (fun z => T z - cellForm U (fun _ => t) U z) f g =
      fun z => localEntry (cellForm (cellDiff d V W) S V) f g z +
        localEntry (cellForm W (cellDiff d S S') V) f g z +
        localEntry (cellForm W S' (cellDiff d V W)) f g z -
        localEntry (cellForm U (fun _ => t) U) f g z := by
    funext z
    rw [← cell_sub]
    exact inner_sub_right _ _ _
  rw [he]
  exact (((hd.pair hs hv hf hg).add (hu.pair hc hv hf hg)).add
    (hu.pair ht hd hf hg)).sub (hu.pulse ht t hf hg)

end Residual
end Critical.Trajectory.FirstContact.Outer
