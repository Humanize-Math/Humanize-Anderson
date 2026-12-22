import Critical.TransitArcInitialCap
import Critical.ResidualTest

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellPairTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


variable {S V W : Ω → Op}

structure CellTest (P : ProbabilityMeasure Ω) (T : Ω → Op) (w A : ℝ) : Prop where
  meas : ∀ f : H, Measurable (fun z => T z f)
  fourth : ∀ {f : H}, ‖f‖ ≤ 16*w^2 → Fourth P (fun z => T z f) A

structure CellLink (S : Ω → Op) (B : ℝ) : Prop where
  meas : ∀ f : H, Measurable (fun z => S z f)
  nn : 0 ≤ B
  bound : ∀ z, ‖S z‖ ≤ B

theorem CellLink.of_meas (hs : Measurable S) (hp : 0 ≤ B) (hb : ∀ z, ‖S z‖ ≤ B) :
    CellLink S B :=
  ⟨fun _ => hs.apply_continuousLinearMap _,hp,hb⟩

theorem CellTest.image (hv : CellTest P V w A) (hs : CellLink S B) :
    CellTest P (fun z => S z * V z) w (B^2*A) := by
  have hm (f : H) := measurable_operator_apply_random S hs.meas (hv.meas f)
  refine ⟨hm,fun {f} hf => (hv.fourth hf).image (hm f) hs.nn ?_⟩
  intro z
  exact (S z).le_of_opNorm_le (hs.bound z) _

def cellForm (V S W : Ω → Op) (z : Ω) : Op :=
  ContinuousLinearMap.adjoint (V z) * (S z * W z)

theorem CellTest.pair (hv : CellTest P V w A) (hs : CellLink S B)
    (hu : CellTest P W w A) (hf : ‖f‖ ≤ 16*w^2) (hg : ‖g‖ ≤ 16*w^2) :
    RMS P (localEntry (cellForm V S W) f g) (B*A) := by
  have h := hv.fourth hf
  have ht := energy_pair h (hu.fourth hg) h.pos (by rw [sq])
  unfold localEntry cellForm
  simp only [ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have hm := measurable_operator_apply_random S hs.meas (hu.meas g)
  have hi : Continuous (fun p : H × H => ⟪p.1,p.2⟫_ℂ) := continuous_fst.inner continuous_snd
  refine second_of (ht.scale hs.nn) (hi.measurable.comp ((hv.meas f).prodMk hm)) (t:=1) ?_ zero_lt_one
    (by rw [one_mul])
  intro z
  rw [one_mul]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((S z).le_of_opNorm_le (hs.bound z) _) (norm_nonneg _)).trans_eq (mul_left_comm _ _ _))

theorem CellTest.pulse (hv : CellTest P V w A) (hs : CellLink S B)
    (t : Op) (hf : ‖f‖ ≤ 16*w^2) (hg : ‖g‖ ≤ 16*w^2) :
    let U := fun z => S z * V z
    RMS P (localEntry (cellForm U (fun _ => t) U) f g) (‖t‖*(B^2*A)) := by
  have hh := hv.image hs
  exact hh.pair ⟨fun _ => measurable_const,norm_nonneg t,fun _ => le_rfl⟩ hh hf hg

end Residual
end Critical.Trajectory.FirstContact.Outer
