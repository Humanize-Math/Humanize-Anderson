import PaperAlignment.FormArcError

/-! The additional observation level has relative radius one. Its
uniform weighted error follows from boundedness of the limit operator. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set Critical.Shield.Alarm.Weighted
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000


def newest {Y : Type*} (e : Y) (r : ℕ → Y) : ℕ → Y
  | 0 => e
  | n+1 => r n

theorem prepend {T : ℕ → Op} {h : H} {η : ℕ → ℝ} {α : ℝ} (U : Op)
    (hu : PaperError T h (fun j => α*(η j)^2) η) :
    PaperError (newest U T) h (fun j => α*(newest 1 η j)^2) (newest 1 η) := by
  obtain ⟨C,p,hC,hh⟩ := hu
  obtain ⟨D,hD,hd⟩ := first_error U h α
  refine ⟨C+D,p,by positivity,?_⟩
  intro j u v
  have ha := u.nonneg
  have hb := v.nonneg
  cases j with
  | zero =>
    simp only [newest,one_pow,mul_one,Nat.cast_zero,zero_add]
    exact (hd u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) ha) hb)
  | succ j =>
    simp only [newest]
    refine (hh j u v).trans ?_
    apply mul_le_mul_of_nonneg_right _ hb
    apply mul_le_mul_of_nonneg_right _ ha
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (sq_nonneg _))
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) p) (by positivity) (by positivity)

end Critical.Form.Units
