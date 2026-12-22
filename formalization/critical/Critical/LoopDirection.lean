import Critical.LoopWeighted
import Critical.LoopInitialSeries

/-! Uniform second differences, including the signed frequencies
of all kinetic readouts. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

def Short (d : I) := squareSum (periodicFrequency 1 d) ≤ 1024

theorem wide_heat (ht : 0 ≤ t) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (k : I) (hd : Short d) :
    |heat Q k d t - main k d t| ≤ 4800000*t*(Real.sqrt t+η) ∧
    |heat Q k d t| ≤ 8192*t := by
  have h := near_form ht he hu hQ (periodicFrequency 1 k) (periodicFrequency 1 d)
  have hh : t*matrixForm 1 (periodicFrequency 1 d) ≤ 128*(8*t) := by
    rw [matrixForm_one,mul_comm t]
    exact (mul_le_mul_of_nonneg_right hd ht).trans_eq (by ring)
  have hs : Real.sqrt (8*t) ≤ 3*Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (Real.sqrt_nonneg _)
  rw [heat_eq]
  refine ⟨(h.cost (by positivity) hh).trans ?_,(h.small_cost hh).trans_eq (by ring)⟩
  linarith only [mul_le_mul_of_nonneg_left hs ht,mul_nonneg ht he]

theorem wide_green (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8)) (k : I) (hd : Short d) :
    |green Q τ k d| ≤ 8192*τ^2 := by
  rw [← heat_integral hQ,sq,← mul_assoc]
  exact integrate ht fun t hs => (wide_heat hs.1 (by norm_num) le_rfl hQ k hd).2.trans
    (mul_le_mul_of_nonneg_left hs.2 (by norm_num))

theorem wide_error (ht : 0 ≤ τ) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (k : I) (hd : Short d) :
    |green Q τ k d - green 1 τ k d| ≤ 9600000*τ^2*(Real.sqrt τ+η) := by
  have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans hu
  have hi : matrixCube 1 η := fun i j => by simpa using he
  rw [← heat_integral hh,← heat_integral (show matrixCube 1 (1/8) from fun i j => by simp),
    ← intervalIntegral.integral_sub ((heat_cont _ _ _).intervalIntegrable _ _)
      ((heat_cont _ _ _).intervalIntegrable _ _),
    show 9600000*τ^2*(Real.sqrt τ+η) = (9600000*τ*(Real.sqrt τ+η))*τ by ring]
  apply integrate ht
  intro u hs
  refine (abs_sub_le _ (main k d u) _).trans ?_
  rw [abs_sub_comm (main k d u)]
  refine (add_le_add (wide_heat hs.1 he hu hQ k hd).1
    (wide_heat hs.1 he hu hi k hd).1).trans ?_
  have h := hs.1
  rw [← add_mul,← add_mul,show (4800000:ℝ)+4800000 = 9600000 by norm_num]
  gcongr <;> exact hs.2

variable (m : UnitTorusMollifier)
def readJet (ε τ : ℝ) (Q : KineticMatrix) (d : I) :=
  ∑' k, green Q τ k d * change m ε k

theorem change_cost :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      Summable (fun k => |change m L⁻¹ k|) ∧ (∑' k, |change m L⁻¹ k|) ≤ L^4*B := by
  obtain ⟨B,hB,h⟩ := strength_bound m
  refine ⟨B,hB,h.mono ?_⟩
  intro L hL
  have hh := change_le_strength m L⁻¹
  have hi := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hh hL.1
  exact ⟨hi,(hi.tsum_le_tsum hh hL.1).trans hL.2⟩

theorem readJet_sum (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8)) (hd : Short d)
    (hi : Summable (fun k => |change m ε k|)) :
    HasSum (fun k => green Q τ k d * change m ε k) (readJet m ε τ Q d) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded _ (hi.mul_left (8192*τ^2)) (fun k => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (wide_green ht hQ k hd) (abs_nonneg _)

theorem readJet_deriv :
    ∀ᶠ L : ℝ in atTop, ∀ {τ : ℝ} {Q : KineticMatrix} {d : I},
      0 ≤ τ → matrixCube Q (1/8) → Short d →
      HasDerivAt (fun h => read m (L⁻¹ * Real.exp (-h)) τ Q d) (readJet m L⁻¹ τ Q d) 0 := by
  obtain ⟨_,_,h⟩ := covariance_bound m
  filter_upwards [uniform_change m,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*m.radius)]
    with L hv hl hx
  intro τ Q d ht hQ hd
  obtain ⟨U,hU,hb⟩ := hv
  have hi := (weighted (h hl hx).1 (covariance_nn m L⁻¹) le_rfl
    (fun k => wide_green ht hQ k hd)).1
  have hz : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num,zero_lt_one⟩
  have hb' (k : I) (t : ℝ) (h' : t ∈ Ioo (-1:ℝ) 1) :
      ‖green Q τ k d * change m (L⁻¹ * Real.exp (-t)) k‖ ≤ 8192*τ^2*U k := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (wide_green ht hQ k hd) (hb k t (Ioo_subset_Icc_self h'))
      (abs_nonneg _) (by positivity)
  have hh := hasDerivAt_tsum_of_isPreconnected
    (g := fun k h => green Q τ k d * covariance m (L⁻¹ * Real.exp (-h)) k)
    (g' := fun k h => green Q τ k d * change m (L⁻¹ * Real.exp (-h)) k)
    (hU.mul_left (8192*τ^2)) isOpen_Ioo isPreconnected_Ioo
    (fun k t _ => (change_at m _ t k).const_mul _) hb'
    hz (by simpa only [neg_zero,Real.exp_zero,mul_one] using hi) hz
  simpa only [neg_zero,Real.exp_zero,mul_one] using hh

end Critical.TwoLoop.Return.Difference
