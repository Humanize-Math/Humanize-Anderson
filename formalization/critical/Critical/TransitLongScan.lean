import Critical.AlarmHalfMesh
import Critical.MeanSetup

/-! A scan to exponent β/4 reaches the shorter dyadic observation even
at the incomplete first interval. It uses the same local tests. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass
local instance transitLongScanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
variable {β : ℝ} {q : Plan β} {m : Method q.setup}
  {φ : UnitTorusMollifier} {L B : ℝ}

theorem ReadyBasis.half (h : m.ReadyBasis φ L B) : m.half.ReadyBasis φ L B :=
  ⟨h.power,h.spread,h.normalized⟩

namespace MeanPath

theorem extended_budget (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/6)^(1/4:ℝ)*K ∧ 1 < (β/2/2/6)^(1/4:ℝ)*K ∧
      8*(10*β)*K < 1/100 := by
  let z := (β/2/2/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/2/2/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/2/2/6)]
    norm_num
  have hu : z ≤ 1/100 := by
    apply (pow_le_pow_iff_left₀ hz.le (by norm_num : (0:ℝ) ≤ 1/100)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [he]
    linarith
  have hr : 1 < z * (2/z) := by rw [mul_div_cancel₀ _ hz.ne']; norm_num
  refine ⟨2/z,(le_div_iff₀ hz).mpr (by linarith),hr.trans_le ?_,hr,?_⟩
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity : 0 ≤ β/2/2/6)
      (by linarith only [hp]) (by norm_num)) (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ hz]
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hu 3) hz.le
  rw [← pow_succ,he] at hl
  linarith only [hl,hz]

end MeanPath
end Critical.Shield.Method
