import Critical.JointMeanReality
import Critical.JointMeanLog

/-! A mean estimate uniform in all observations. The only low-order
input here is the integrated first cumulant. -/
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


open Alarm.Mass.Force
namespace PointCut

def FirstAt (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  radiusTime x * (∫ z, ‖tensor (I := Fin 1) (supply P) (courseField a j x) x z‖) ≤
    (coupling a.i.strength a.i.ε)^(63/32:ℝ)

theorem mean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : MovingProbes m) {f D : ℝ} (hf : 0 < f) (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+|Real.log z|) →
    |∫ ω, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) ∂(supply P)| ≤ z/4 := by
  obtain ⟨C,b,hC,hb,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨A,hA,hE⟩ := edges hb
  obtain ⟨H,hH,h⟩ := Point.mean_bound (μ := supply P)
  filter_upwards [hk,Point.eventual_weight hf (by positivity : 0 ≤ H*(1+C*A)) hD] with N hn hd
  intro a ha he j hj x hx ho z hz hz' u v hsep
  subst N
  obtain ⟨hu,_,hk⟩ := hn rfl he hj hx
  obtain ⟨hv,hs⟩ := he.control_stationary hm hj hx
  have hg : coupling a.i.strength a.i.ε = a.i.strength/Real.sqrt a.i.length := rfl
  have h₀ : 0 ≤ coupling a.i.strength a.i.ε :=
    div_nonneg a.i.coupling_pos.le (Real.sqrt_nonneg _)
  have h₁ : coupling a.i.strength a.i.ε ≤ (2*Real.pi)/Real.sqrt a.i.length := by
    rw [hg]
    exact div_le_div_of_nonneg_right he.strength (Real.sqrt_nonneg _)
  have h₂ := hk (half_pos (peeling x)) (by unfold radiusTime; ring)
  refine le_trans ?_ (hd h₀ h₁ hz hz' (by positivity) hsep)
  exact h hu h₀ hC hA hE hv hs h₂ ho u v

theorem envelope {j : ℕ} (hj : j ≤ a.r.k) {x : ℝ} (hx : x ∈ a.r.arc j)
    (he : AdmissibleRecord W φ q m L B J a) (u v : UnitTorus) (ω : Space Ω) :
    physicalRoughKernelEnvelope (peeling x) (Real.exp x) (courseField a j x ω) u v =
      |Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω)| := by
  have h := physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _
    (he.preserves_all hj hx ω) u v
  have heq : ‖physicalHeatSmoothedKernel (peeling x) (courseField a j x ω) (u,v)‖ =
      |(physicalHeatSmoothedKernel (peeling x) (courseField a j x ω) (u,v)).re| :=
    (congrArg norm h.symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs])
  rw [Point.eval,physicalRoughKernelEnvelope,heq,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (Real.exp x)^6*(1+dist u v / Real.exp x)^16)]

end PointCut
end Critical.Shield.Method

