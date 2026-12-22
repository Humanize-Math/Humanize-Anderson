import PaperAlignment.PrefixMargin

/-! The manuscript threshold uses the integer part of the logarithmic
length. On the recorded physical corridor it is eventually larger than
the net threshold with unit coefficient. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open OffBall.Source

def paperThreshold (i : Cutoff) :=
  coupling i.strength i.ε * (1+Real.log (⌊i.length⌋₊:ℝ))^4

theorem threshold_le (ha : AdmissibleRecord W φ q m L B J a) (hn : 10 ≤ a.i.length) :
    roughThreshold 1 a.i.length 4 ≤ paperThreshold a.i := by
  let i := a.i
  have hi : Real.pi ≤ i.strength := by
    unfold i
    obtain ⟨N,p,_,_,_,_,_,_,_,_,rfl⟩ := ha
    change Real.pi ≤ p.i.strength
    have hp : 0 < N := by rw [← p.size.length]; exact p.i.length_pos
    have hu := p.size.upper
    rw [Cutoff.y,p.size.length,div_le_iff₀ (sq_pos_of_pos p.i.coupling_pos)] at hu
    apply (sq_le_sq₀ Real.pi_pos.le p.i.coupling_pos.le).mp
    apply le_of_mul_le_mul_left _ hp
    linarith only [hu]
  let n := (⌊i.length⌋₊:ℝ)
  have hl : i.length < n+1 := Nat.lt_floor_add_one _
  have hn' : 9 ≤ n := by change 10 ≤ i.length at hn; linarith
  have hp : 0 < n := by linarith
  have hb : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hu : 1 + Real.log i.length ≤ 9/8*(1+Real.log n) := by
    have h := Real.log_le_log i.length_pos
      (show i.length ≤ 9/8*n by linarith only [hl,hn'])
    rw [Real.log_mul (by norm_num) hp.ne'] at h
    linarith only [h,hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)]
  have he : (1 + Real.log i.length)^4 ≤ i.strength*(1+Real.log n)^4 := by
    have h₀ : 0 ≤ 1 + Real.log i.length :=
      add_nonneg zero_le_one (Real.log_nonneg (by change 10 ≤ i.length at hn; linarith))
    refine (pow_le_pow_left₀ h₀ hu 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((by norm_num : ((9:ℝ)/8)^4 ≤ 2).trans
      (Real.two_le_pi.trans hi)) (by positivity)
  change 1*i.length^(-1/2:ℝ)*(1+Real.log i.length)^4 ≤
    i.strength/Real.sqrt i.length*(1+Real.log n)^4
  rw [show -(1:ℝ)/2 = -(1/2) by ring,Real.rpow_neg i.length_pos.le,
    ← Real.sqrt_eq_rpow,one_mul,div_eq_mul_inv,mul_comm i.strength,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem enlarge_tail {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → UnitTorusOperator} {t w z₀ c : ℝ} {ht : 0 < t} (hw : 0 < w)
    (hN : 0 < N) (hc : 0 < c) (hz₀ : 0 ≤ z₀) (h₀ : z₀ ≤ 1)
    (h : RoughWindow μ V ht w N z₀ 1 c 1) (hT : 1 ≤ T)
    (o : UnitTorus) {z : ℝ} (hz : z₀ ≤ z) (hu : z ≤ T) :
    μ {ω | z < physicalRoughKernelSupremum ht w (V ω) o} ≤
      ENNReal.ofReal (Real.exp (-(c/T^2*N*z^2))) := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  have he : {ω | z < physicalRoughKernelSupremum ht w (V ω) o} ⊆
      (physicalRoughKernelGood ht w (min z 1) V o)ᶜ := by
    intro ω hω hg
    exact (not_le_of_gt hω)
      (((physicalRoughKernelSupremum_le_iff ht hw _ _).mpr hg).trans (min_le_left _ _))
  refine (measure_mono he).trans ((h o (min z 1)
    ⟨le_min hz h₀,min_le_right _ _⟩).trans ?_)
  rw [one_mul]
  have hb : z/T ≤ min z 1 :=
    le_min (div_le_self (hz₀.trans hz) hT) ((div_le_one hp).mpr hu)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [show c/T^2*N*z^2 = c*N*(z/T)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hz₀.trans hz) hp.le) hb 2)
    (mul_nonneg hc.le hN.le)

end Critical.Shield.Alarm.Selection