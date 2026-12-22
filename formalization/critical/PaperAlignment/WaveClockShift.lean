import PaperAlignment.WaveClockWindow

/-! Transform a bound on the change of the two measured coordinates into
an estimate for the actual, untruncated interior clock. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


open Modes

private theorem stable_clock {v b p q a L : ℝ} (hL : 1 ≤ L) (hb : 0 < b)
    (hbl : 1 ≤ L*b) (ha : 1 ≤ a) (hp : |p| ≤ 2)
    (hx : 1 ≤ a*p/v) (hy : 1 ≤ a*q/b) (hv : b/2 ≤ v) :
    |clock (a*p/v) - clock (a*q/b)| ≤
        2*a*L*|p-q| + 8*a*L^2*|v-b| := by
  have hL' := zero_lt_one.trans_le hL
  have ha' := zero_lt_one.trans_le ha
  · have hv' : 0 < v := by linarith
    have h₁ : 1/b ≤ L := (div_le_iff₀ hb).mpr hbl
    have h₂ : 1/v ≤ 2*L := (div_le_iff₀ hv').mpr (by nlinarith)
    have ht : a*p/v-a*q/b = a*(1/b)*(p-q) + a*p*(1/v)*(1/b)*(b-v) := by
      field_simp
      ring
    refine (clock_lipschitz hx hy).trans ?_
    rw [ht]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    simp only [abs_mul,abs_of_pos ha', abs_of_pos (one_div_pos.mpr hb),
      abs_of_pos (one_div_pos.mpr hv'),abs_sub_comm b v]
    calc
      _ ≤ 2*(a*L*|p-q| + a*2*(2*L)*L*|v-b|) := by gcongr
      _ = _ := by ring

def centerClock (G : Four) (v : ℝ) := 2*Real.pi^2*Real.sqrt G.det/v

def shiftPrice (D : ℝ) :=
  (2*(2*Real.pi^2)*9*2592+8*(2*Real.pi^2)*9^2)*|D|

theorem shift_read {G H : Four} {b v N d : ℝ}
    (hn : 1 ≤ N) (hd : 0 ≤ d) (hu : d ≤ 1/100)
    (hH : matrixCube H (1/64))
    (hl : 1/(9*N) ≤ b) (hb : b ≤ 1/2)
    (hg : ∀ i j, |G i j - H i j| ≤ d/N) (hv : |v-b| ≤ d/N^2) :
    matrixCube G (1/32) ∧ 1 ≤ centerClock G v ∧
    |clock (centerClock G v) - clock (centerClock H b)| ≤
      (2*(2*Real.pi^2)*9*2592+8*(2*Real.pi^2)*9^2)*d := by
  have hn' := zero_lt_one.trans_le hn
  have hd' := div_le_self hd hn
  have hG : matrixCube G (1/32) := by
    intro i j
    exact (abs_sub_le _ (H i j) _).trans ((add_le_add (hg i j) (hH i j)).trans (by linarith))
  have hHH : matrixCube H (1/32) :=
    fun i j => (hH i j).trans (by norm_num)
  have he := TwoLoop.Return.det_control (by norm_num : (0:ℝ) ≤ 1/32) le_rfl hG
  have hm := TwoLoop.Return.det_control (by norm_num : (0:ℝ) ≤ 1/32) le_rfl hHH
  have h₀ : 1/2 ≤ Real.sqrt G.det := by linarith [abs_le.mp he]
  have h₁ : Real.sqrt G.det ≤ 2 := by linarith [abs_le.mp he]
  have h₂ : 1/2 ≤ Real.sqrt H.det := by linarith [abs_le.mp hm]
  have h₃ : 0 < b := (by positivity : 0 < 1/(9*N)).trans_le hl
  have h₄ : 1 ≤ (9*N)*b := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hl
  have hf : 0 < v ∧ v ≤ 1 := by
    have hh : d/N^2 ≤ 1/(18*N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hu hn'.le]
    have hh' : 1/(9*N) = 2*(1/(18*N)) := by field_simp; ring
    constructor <;> linarith [abs_le.mp hv]
  have high {w q : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hq : 1/2 ≤ q) :
      1 ≤ 2*Real.pi^2*q/w := by
    rw [le_div_iff₀ hw,one_mul]
    exact hw'.trans ((by norm_num : (1:ℝ) ≤ 2*(1/2:ℝ)).trans
      (mul_le_mul constant_lower hq (by norm_num) (by positivity)))
  have ht := high hf.1 hf.2 h₀
  have hq := capRoot_compare hHH hg
  rw [capRoot,min_eq_right h₁,max_eq_right h₀] at hq

  refine ⟨hG,ht,?_⟩
  have hh : b/2 ≤ v := by
    have h₅ : d/N^2 ≤ b/2 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2))
      rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hu hn'.le]
    linarith [abs_le.mp hv]
  have hstrong : |clock (centerClock G v) - clock (centerClock H b)| ≤
      2*(2*Real.pi^2)*(9*N)*|Real.sqrt G.det-Real.sqrt H.det| +
      8*(2*Real.pi^2)*(9*N)^2*|v-b| := by
    apply stable_clock (by linarith) h₃ h₄
      ((by norm_num : (1:ℝ) ≤ 2).trans constant_lower) _ ht (high h₃ (by linarith) h₂) hh
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact h₁
  refine hstrong.trans ((add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq ?_)
  field_simp
  ring

end Critical.Waves
