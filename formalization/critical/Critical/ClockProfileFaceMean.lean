import Critical.ClockProfileBackward
import Critical.ModulationFace

/-! The backward scalar estimate is a bound for the mean on the original probability space. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileFaceMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}

namespace Projected
variable (p : s.Projected x K N δ)


theorem window_time (hN : 2 ≤ N) (hl : N ≤ L)
    (hw : Window N (Real.exp (p.beginTime+L))) : radiusTime p.beginTime ≤ 1/N := by
  have hn : 0 < N := by linarith only [hN]
  have h₀ : N ≤ Real.exp L := by linarith only [hl,Real.add_one_le_exp L]
  have hu := hw.upper
  rw [Real.exp_add,mul_pow] at hu
  rw [radiusTime,le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ hn
  rw [one_mul,mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le h₀ 2) (sq_nonneg _)).trans hu

theorem lower_scale (hx : Trajectory.Body.Safe β J L x) (hN : 2 ≤ N)
    (hl : N ≤ L) (hu : L ≤ 2*N) : 1/N ≤ x.2.1^2 := by
  have hn : 0 < N := by linarith only [hN]
  have h := pow_le_pow_left₀ Real.pi_nonneg hx.strength.1 2
  rw [mul_pow,Real.sq_sqrt (hn.trans_le hl).le] at h
  rw [div_le_iff₀ hn]
  linarith only [h,mul_le_mul_of_nonneg_left hu (sq_nonneg x.2.1),
    pow_le_pow_left₀ zero_le_two Real.two_le_pi 2]

theorem scalar_law (hx : Trajectory.Body.Safe β J L x) :
    ((s.firstOperator hx p.face).mean (Seed.product P) 0 0).re =
      radiusTime p.beginTime * TwoLoop.Physical.M p.retained (p.data.index 0) 0 p.beginTime := by
  have hw := (m.scalar_cost W φ q (record s.pos x) (s.mesh x) (s.start x)
    (s.fits_at x) (Trajectory.Body.principal s.pos x hx s.large) s.step
    ((s.mesh x).onArc p.face.bound p.face.inside) (s.sample x).x).2
  simp only [Mesh.onArc,neg_neg] at hw
  change _ = radiusTime p.beginTime *
    ∫ z, Alarm.Kernel.constant (courseField (s.sample x) (p.data.index 0) p.beginTime) z
      ∂supply P at hw
  rw [p.ufield hx] at hw
  exact hw

theorem flat (hx : Trajectory.Body.Safe β J L x) :
    p.visit.p.a.ω 0 = 1 := by
  have ho : p.visit.p.Origin W φ (2+1) B := by rw [p.source]; exact (s.valid hx).origin
  obtain ⟨G,hG,_,he⟩ := ho.reference 0
  rw [he]
  simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]

theorem scalar_identity (h : p.Ready) (hx : Trajectory.Body.Safe β J L x) :
    let b := s.firstOperator hx p.face
    let a := TwoLoop.Physical.α p.retained (p.data.index 0) (Trajectory.Body.G x) p.beginTime
    let b' := TwoLoop.Physical.B p.retained (p.data.index 0) (Trajectory.Body.G x) p.beginTime
    |(b.mean (Seed.product P) 0 0).re+p.coeff/8*
      ProbabilityTheory.variance (Alarm.Kernel.constant b.field) π₀| =
      |Real.exp (radiusTime p.beginTime)*a+1/(16*Real.pi^2)| * b' := by
  intro b a b'
  have hb : 0 < b' := (h.bounds _ (p.data.prior 0) _ (p.chosen 0)).1
  have ha : Real.exp (radiusTime p.beginTime)*a*b' =
      (b.mean (Seed.product P) 0 0).re := by
    unfold b
    rw [p.scalar_law hx]
    unfold a TwoLoop.Physical.α Mass.factor freeHeatSymbol
    rw [p.flat hx,mul_one]
    let t := radiusTime p.beginTime
    let u := TwoLoop.Physical.M p.retained (p.data.index 0) 0 p.beginTime
    change Real.exp t * (2*t*Real.exp (-t)*u/(2*b')) * b' = t*u
    rw [Real.exp_neg]
    field_simp
    ring
  have he : p.coeff/8*ProbabilityTheory.variance (Alarm.Kernel.constant b.field) π₀ =
      1/(16*Real.pi^2)*b' := by
    unfold b
    rw [← p.first_charge hx]
    unfold b' coeff TwoLoop.Physical.B firstCharge
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← ha,he,← add_mul,abs_mul,abs_of_pos hb]

theorem mean_bound (h : p.Ready) (hx : Trajectory.Body.Safe β J L x) (hN : 2 ≤ N)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hw : Window N (Real.exp (p.beginTime+L)))
    (hc : 8 ≤ p.C) (hω : p.data.ω ≤ 1) (hd : δ ≤ 1) :
    let b := s.firstOperator hx p.face
    |(b.mean (Seed.product P) 0 0).re+p.coeff/8*
      ProbabilityTheory.variance (Alarm.Kernel.constant b.field) π₀| ≤
      x.2.1^2*(K*N^(-δ))/6144 := by
  refine (p.scalar_identity h hx).trans_le ?_
  exact p.data.backward h hc
    (by rw [div_le_one (by positivity)]; nlinarith only [Real.two_le_pi])
    hω hd (p.window_time hN hl hw) (lower_scale hx hN hl hu)

end Projected
end Gauge
end Critical.Shield.Method.Vary
