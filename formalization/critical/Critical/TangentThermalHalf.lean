import Critical.TangentThermalTrack
import Critical.TangentStartForwardUniform

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalHalfFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
open RealAxis.HeatSymbol


local notation "Op" => UnitTorusOperator
local notation "Ends" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body

namespace Aperture

/-- Decreasing the screening time keeps the same Hamiltonian. This permits testing
at a shorter heat time without crossing any insertion. -/
def full : Contact Z (δ/4) where
  s := a.s
  b := a.b
  a := a.a
  principal := a.principal
  pos := div_pos a.pos (by norm_num)
  gap z u := (mul_le_mul_of_nonneg_right (show δ/4 ≤ δ by linarith only [a.pos])
    (sq_nonneg _)).trans (a.gap z u)

theorem half_time : time (-Real.log (Real.exp (-a.s)/2)) = a.S/4 := by
  rw [time,neg_neg,Real.exp_log (by positivity),Contact.S,time]
  ring

theorem increase (u : UnitTorusL2) :
    (⟪a.a.L a.s u,u⟫_ℂ).re ≤ (⟪a.a.L (-Real.log (Real.exp (-a.s)/2)) u,u⟫_ℂ).re := by
  have hh : Screen.corr a.a a.S = a.a.L a.s := by
    rw [Contact.S,time,Screen.corr_radius a.a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hq : Screen.corr a.a (a.S/4) = a.a.L (-Real.log (Real.exp (-a.s)/2)) := by
    rw [←half_time a,time,Screen.corr_radius a.a (Real.exp_pos _),Real.log_exp,neg_neg]
  rw [←hh,←hq]
  have hs := a.positive
  have ht : 0 < a.S/4 := by positivity
  refine hasSum_le (fun k => ?_) (Screen.corr_sum a.a hs u) (Screen.corr_sum a.a ht u)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hk := a.a.pos k
  unfold correctionSymbol
  exact div_le_div_of_nonneg_left hk.le
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hk))) (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hs]) hk.le)) 1)

def half : Contact Z (δ/4) where
  s := -Real.log (Real.exp (-a.s)/2)
  b := a.b
  a := a.a
  principal := a.principal
  pos := div_pos a.pos (by norm_num)
  gap z u := by
    rw [half_time a]
    have h := a.gap z u
    rw [screened_apply,inner_add_left,Complex.add_re] at h ⊢
    calc
      _ ≤ a.S*(⟪a.b.A z u,(u:UnitTorusL2)⟫_ℂ).re/4 +
          a.S*(⟪a.a.L a.s u,(u:UnitTorusL2)⟫_ℂ).re/4 := by
            change δ*_ ≤ a.S*_ at h
            linarith only [h]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (increase a (u:UnitTorusL2)) a.positive.le]

theorem half_size : (half a).S = a.S/4 := half_time a

theorem full_green (z : Z) : (full a).G z = a.G z :=
  ((full a).inverse z).unique (a.inverse z)

theorem full_insertion (z : Z) (v : State) : insertion (full a) z v = insertion a z v := by
  ext1 f
  change kineticJet v (lift (full a) z f) = kineticJet v (lift a z f)
  apply congrArg
  apply Subtype.ext
  exact DFunLike.congr_fun (full_green a z) f

theorem reduce (z : Z) (v : State) (V : Z → Op) (p : Ends) :
    -⟪a.G z (markedSource a p.1),(insertion a z v + V z*a.G z) (markedSource a p.2)⟫_ℂ =
    (((half a).base^2:ℝ):ℂ)*⟪cooled (full a) (half a) p.1 z,
      sandwich (half a) z v (V z) (cooled (full a) (half a) p.2 z)⟫_ℂ := by
  have he := marked_replay (full a) (half a) rfl (z:=z) v V V p
    (fun z => sandwich (half a) z v (V z)) rfl
  have hz : (full a).b.V z - (half a).b.V z = 0 := sub_self _
  rw [full_green,full_insertion] at he
  simp only [onLeft,onRight,markDiff,changeJet,hz,sub_self,ContinuousLinearMap.zero_apply,
    map_zero,inner_zero_left,inner_zero_right,mul_zero,sub_zero] at he
  exact he

end Aperture
end Critical.Shield.Method.Vary.Gauge.Shot

