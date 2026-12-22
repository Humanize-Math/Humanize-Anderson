import Critical.JointResidualChain
import Critical.JointResidualRate
import Critical.JointOffMeshPrice

/-! All nonzero terms are in a suffix of logarithmic length. The
possible shortened last step is not charged a full geometric stride. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

variable {j i : ℕ} {x : ℝ} (s : PointCut a j x)

private theorem full_point (a : Course (Space Ω) m) (hi : i < a.r.k) :
    a.r.logPoint i = a.r.logPoint 0 + (i:ℝ)*stride q.setup := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := OffBall.Collar.full_step a.r i hi
    have hh := zero_lt_one.trans (OffBall.Collar.ratio_large q.setup)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← ih (Nat.lt_of_succ_lt hi)]
    rw [Mesh.logPoint,min_eq_left hi.le, Mesh.logPoint,min_eq_left (Nat.le_of_succ_le hi.le)]
    change Real.log (OffBall.Collar.radius _ _) = _
    rw [h,OffBall.Collar.fullRadius,Real.log_mul hh.ne' (Real.sqrt_pos.mpr (a.r.pos i)).ne',add_comm]
    rfl

theorem suffix_lower :
    x - 20*Real.log a.i.length ≤ a.r.logPoint (s.first+1) := by
  have hh : x - 20*Real.log a.i.length = fineTime a x := by
    unfold fineTime
    rw [Real.log_mul (Real.rpow_pos_of_pos a.i.length_pos _).ne' (Real.exp_pos _).ne',
      Real.log_rpow a.i.length_pos,Real.log_exp]
    ring
  rw [hh]
  cases s with
  | initial h => exact h.le.trans (a.r.logPoint_mono (Nat.zero_le _))
  | mesh _ _ _ hu => exact hu.le

def countFactor (q : Plan β) := 3+20/stride q.setup

theorem countFactor_pos (q : Plan β) : 0 < countFactor q := by
  have := stride_pos q.setup
  unfold countFactor
  positivity

theorem suffix (hn : 1 ≤ a.i.length) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) :
    ((Finset.Ico s.first (j+1)).card : ℝ) ≤ countFactor q*(1+Real.log a.i.length) := by
  have hd := stride_pos q.setup
  have hl := Real.log_nonneg hn
  have h₀ : (j:ℝ) ≤ (s.first:ℝ)+2+20*Real.log a.i.length/stride q.setup := by
    by_cases h : s.first + 2 ≤ j
    · have h₁ : s.first+1 < a.r.k := by omega
      have h₂ : j-1 < a.r.k := by omega
      have h₃ := s.suffix_lower
      have h₄ := (a.r.logPoint_mono (show j-1 ≤ j by omega)).trans hx.1
      rw [full_point a h₁,Nat.cast_succ] at h₃
      rw [full_point a h₂,Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_one] at h₄
      rw [← sub_le_iff_le_add',le_div_iff₀ hd]
      linarith only [h₃,h₄]
    · have h' : (j:ℝ) ≤ (s.first:ℝ)+2 := by exact_mod_cast (show j ≤ s.first+2 by omega)
      exact h'.trans (le_add_of_nonneg_right (by positivity))
  rw [Nat.card_Ico,Nat.cast_sub (Nat.le_succ_of_le s.index_le),Nat.cast_succ,countFactor]
  have h₅ : 0 ≤ 20/stride q.setup := by positivity
  rw [show 20*Real.log a.i.length/stride q.setup =
    20/stride q.setup*Real.log a.i.length by ring] at h₀
  linarith only [h₀,h₅,hl]

def ratioAt (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (i : ℕ) :=
  Real.exp (right a j x i - x)

theorem ratioAt_bounds (hn : 1 ≤ a.i.length) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j)
    (hi : i ∈ Finset.Ico s.first (j+1)) :
    let b := ratioAt a j x i
    0 < b ∧ b ≤ 1 ∧ |Real.log b| ≤ 20*Real.log a.i.length ∧
      (j:ℝ)-i+2 ≤ countFactor q * 2 * (1+|Real.log b|) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  have hh := (s.interval hl (Nat.le_of_lt_succ hu) hx).2.2.2
  have he : x - 20*Real.log a.i.length ≤ right a j x i := by
    unfold right
    split
    · exact sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg hn))
    · exact s.suffix_lower.trans (a.r.logPoint_mono (Nat.succ_le_succ hl))
  dsimp only [ratioAt]
  rw [Real.log_exp,abs_of_nonpos (sub_nonpos.mpr hh)]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (sub_nonpos.mpr hh), by linarith only [he], ?_⟩
  have hd := stride_pos q.setup
  have h₀ : (j:ℝ)-i ≤ 2 + (x-right a j x i)/stride q.setup := by
    by_cases h : i+2 ≤ j
    · have h₁ : i+1 < a.r.k := by omega
      have h₂ : j-1 < a.r.k := by omega
      have h₄ := (a.r.logPoint_mono (show j-1 ≤ j by omega)).trans hx.1
      rw [full_point a h₂,Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_one] at h₄
      rw [right,if_neg (show i ≠ j by omega),full_point a h₁,Nat.cast_succ,
        ← sub_le_iff_le_add',le_div_iff₀ hd]
      linarith only [h₄]
    · have h' : (j:ℝ) ≤ (i:ℝ)+2 := by exact_mod_cast (show j ≤ i+2 by omega)
      exact (show (j:ℝ)-i ≤ 2 by linarith only [h']).trans
        (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hh) hd.le))
  have h₁ : 0 ≤ (x-right a j x i)/stride q.setup := div_nonneg (sub_nonneg.mpr hh) hd.le
  unfold countFactor
  rw [div_eq_mul_inv] at h₀ h₁ ⊢
  linarith only [h₀,h₁,hh,inv_nonneg.mpr hd.le]

end PointCut
end Critical.Shield.Method

