import Critical.AnnulusFreeGradientJump
import PaperAlignment.PowerMarkedApply
import Critical.AnnulusFreeGradientNeighbour

/-! The two-input gradient price at the unmarked physical heat time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance earlierPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)
local notation "r₀" => Real.sqrt (s.grid.t (i+1))

open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

open Tangent.Cylindrical Tangent.Cylindrical.Channel Tangent.Cylindrical.Local Metric
variable {n : ℕ} {R L : ℝ}

variable {G : ℝ}

variable {ε Y : ℝ} {p : UnitTorus × UnitTorus}

open Tangent Shot
open private sandwiched_inner from Critical.AnnulusFreeGradientDifference
def motionColumn (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :=
  column a z (show 0 < a.S / 16 by linarith only [a.positive]) x

theorem motion_jump_eq (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : UnitTorusOperator)
    (p : UnitTorus × UnitTorus) :
    Reading.jump a z T p = ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel
      (show 0 < a.S/16 by linarith only [a.positive]) (sandwiched a z T) p := by
  rw [sandwiched_inner,Reading.jump,div_eq_mul_inv,Complex.ofReal_mul,mul_assoc]
  rfl

structure MotionColumns (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (κ r G N : ℝ) : Prop where
  high : ∀ x, ScaledEighth (motionColumn a z x) x (4*κ) r G
  higher : ∀ x, ScaledSixteenth (motionColumn a z x) x 0 r N
  tail : ∀ x, ‖weightedColumn (16*κ) r x (motionColumn a z x)‖ ≤ N

open Shot
theorem paired_motion_price (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hG : 1 ≤ G)
    (hn : 2 ≤ N) (hm : N ≤ U) (hε : Real.exp (-(κ/8)*(R/r)) ≤ 1/U^12)
    (hz : h.EnergyBound (coord n) k (w.2.1.2.1*G) z)
    (hz' : h.EnergyBound (coord n) k (w.2.1.2.1*G) z')
    (h₁ : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (h₂ : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hu₁ : h.Expresses (coord n) k z) (hu₂ : h.Expresses (coord n) k z')
    (hcol : MotionColumns a z κ r G N) (hcol' : MotionColumns a z' κ r G N)
    (hx : ∀ x ∈ ({p.1,p.2} : Set UnitTorus),
      ‖motionColumn a z x-motionColumn a z' x‖ ≤ 1/U^220)
    {d : Directions n} (hd : h.gradientNearby n k z z' d p.2 ((1/U^12)*(w.2.1.2.1*G)) R)
    (hp : columnAllowanceWide q.setup (by positivity : 0 < κ/8) C G G 0 ≤ G^3) :
    ‖Reading.jump a z (h.jointRate (coord n) k z d) p -
      Reading.jump a z' (h.jointRate (coord n) k z' d) p‖ ≤
      5*(1/U^12)*(w.2.1.2.1*G^3)*‖d‖ := by
  have hN : 0 ≤ N := by linarith only [hn]
  have hU : 0 < U := by linarith only [hm,hn]
  have hnn := zero_le_one.trans hG
  have hk' : 0 < 4*(κ/8) := by positivity
  have h₃ : Real.exp (-(4*(κ/8))*(R/r)) ≤ 1/U^12 := by
    refine le_trans ?_ hε
    have hu : 1 ≤ U^12 := one_le_pow₀ (by linarith only [hn,hm])
    have hv := Real.exp_le_one_iff.mp (hε.trans ((div_le_one (by positivity : 0 < U^12)).mpr hu))
    rw [Real.exp_le_exp]
    linarith only [hv]
  have h₄ (x : UnitTorus) (hx' : x ∈ ({p.1,p.2} : Set UnitTorus)) : HeatedColumn s k
      ((((1/U^12)⁻¹:ℝ):ℂ) • (motionColumn a z x - motionColumn a z' x)) x (4*(κ/8)) r
      (baseMoment hk' r G) (smoothingMoment (4*(κ/8)) r G) := by
    have h₀ := ((hcol.higher x).mono hr hN hm).agreement_unweighted
      ((hcol'.higher x).mono hr hN hm) (hn.trans hm) hr hk.le
      ((hcol.tail x).trans hm) ((hcol'.tail x).trans hm) (hx x hx')
    exact (h₀.relax hr le_rfl zero_le_one hG).heat hj hr ht' hk'
  have hf := dimension_fee_wide q.setup (by positivity : 0 < κ/8) hr hu ha hnn hg hc
    (pow_nonneg hnn 3) hp
  simp only [mul_zero,Real.exp_zero,one_mul] at hf
  let Y := 5*(1/U^12)*(w.2.1.2.1*G^3/r^6)
  obtain ⟨fee⟩ := h.heated_neighbour (a:=a) (ht:=show 0 < a.S /16 by linarith only [a.positive]) (p:=p) (Y:=Y) hj hr hu hb hb' hc ht' hk'
    (mul_nonneg hg hnn) h₃ hz hz' h₁ h₂
    (fun x => ((hcol.high x).relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hk])
      hnn le_rfl).heat hj hr ht' hk')
    (fun x => ((hcol'.high x).relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hk])
      hnn le_rfl).heat hj hr ht' hk') h₄ hd (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hf (by positivity))
  rw [motion_jump_eq,motion_jump_eq,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by have := a.positive; positivity)]
  have he (T U : UnitTorusOperator) : physicalHeatSmoothedKernel
      (show 0 < a.S/16 by linarith only [a.positive]) (T-U) p =
      physicalHeatSmoothedKernel (show 0 < a.S/16 by linarith only [a.positive]) T p -
      physicalHeatSmoothedKernel (show 0 < a.S/16 by linarith only [a.positive]) U p := by
    rw [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
    rfl
  rw [←he]
  refine (mul_le_mul_of_nonneg_left (fee.diff hu₁ hu₂ hk'.le hr)
    (pow_nonneg a.positive.le 3)).trans_eq ?_
  unfold Y
  rw [ha]
  field_simp
  <;> ring

end Gauge.Room
end Critical.Shield.Method.Vary
end