import Critical.AnnulusFreeLimits
import Critical.AnnulusDriftDefect

/-! Identification of the later-column tests with the original drift
term, without changing the masks or the reference kinetic energy. -/
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory RealAxis Trajectory.FirstContact GreenSum
open Shield.Method.Vary.Gauge.Shot
open scoped ENNReal FixedMass InnerProductSpace
local instance annularGTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β) (h : 2*b.S ≤ a.S)
  (z : Y) (T : Y → UnitTorusOperator)

def releasedDifference (a b : Contact Y β) (h : 2*b.S ≤ a.S) :=
  stripDiff a b (τ:=b.S/16) (by linarith only [h,b.positive]) (by linarith)

theorem reduce_column (P : UnitTorusOperator) (x : UnitTorus) :
    earlier b (pre (earlier b) (releasedDifference a b h) P (broad a h x)) =
      pulse a x - exchange a b (P (pulse a x)) := by
  have he : ∀ u, earlier b (releasedDifference a b h (earlier b u)) = exchange a b u :=
    stripDiff_heat a b (show 0 < b.S/16 by linarith only [b.positive])
  have hp : earlier b (broad a h x) = pulse a x := heat_broad a b.positive h x
  rw [pre_image (earlier b) _ P _ (exchange a b) he,hp]

theorem reduce_returned (x : UnitTorus) :
    old a b h (releasedDifference a b h) x z = returned a b z (pulse a x) := by
  have hp : earlier b (broad a h x) = pulse a x := heat_broad a b.positive h x
  rw [old,warm,reduce_column,gcol,hp,returned,increment,ContinuousLinearMap.add_apply,
    exchange,increase]
  abel

theorem reduce_plain (x : UnitTorus) :
    plain a b h (releasedDifference a b h) x = bridge a b (pulse a x) := by
  rw [plain,fixed,reduce_column,bridge,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,exchange]

theorem drift_actual (x : UnitTorus × UnitTorus) :
    drift a b z (T z) x =
      difference a b h (releasedDifference a b h) T (b.base/a.base) x.1 x.2 z := by
  rw [slip_entry,difference,reduce_returned,reduce_returned,reduce_plain,reduce_plain]

theorem drift_bill {μ : Measure Y} {N θ M : ℝ}
    (hp : GreenSum.Room N θ (roomCost β)) (hm : 0 ≤ M) (hs : a.S ≤ 1)
    (hr : a.S/b.S ≤ GreenSum.fee N)
    (u : Limits a b h (releasedDifference a b h) a.field T μ N M)
    (x : UnitTorus × UnitTorus) :
    eLpNorm (fun z => drift a b z (T z) x) 128 μ ≤
      ENNReal.ofReal (N^(1/5000:ℝ)*N^(-1/8:ℝ)*M/8) := by
  have hl : b.S ≤ a.S := by linarith only [h,b.positive]
  have hc : |b.base/a.base| ≤ 1 := by
    rw [abs_of_pos (div_pos b.base_pos a.base_pos),div_le_iff₀ a.base_pos,one_mul,
      b.base_eq,a.base_eq]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hl)) _
  simp_rw [drift_actual a b h _ T x]
  exact u.green hp hm hc (stripDiff_norm a b hl) hs hr
    (fun z => Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)) _ _

end Critical.Tangent.Reading
