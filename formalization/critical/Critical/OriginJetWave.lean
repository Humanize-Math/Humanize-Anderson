import Critical.OriginJetError
import Critical.ModulationCollect

/-! Composition of the short-range Born estimates with the actual
screened resolvent in the differentiated covariance. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Outer
local notation "μ" => (P : Measure Z)

variable {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Z)}
  {i : Cutoff} {g c d v b H₀ E B R : ℝ} {Q : KineticMatrix}

def jetCost (φ : UnitTorusMollifier) (i : Cutoff) (g : ℝ) :=
  Real.sqrt (g^2*(energyPrice φ/i.ε^4))

theorem jet_test (hi : i.ε * φ.radius < 1 / 2) (hr : 0 ≤ r) :
    ShiftTests P (freeNoise φ W i g) k r (jetCost φ i g) := by
  have hz (x : ℝ) (hx : 0 ≤ x) : Tested P (fun _ => 0) x :=
    ⟨fun _ => 0,⟨hx,fun _ => le_rfl,measurable_const,integrable_const _,by simp [sq_nonneg]⟩,
      fun _ => (norm_zero).le⟩
  refine ⟨free_test k φ W i hi g,?_,?_⟩
  · simp only [free_commutes,ContinuousLinearMap.zero_apply]
    exact hz _ (mul_nonneg hr (Real.sqrt_nonneg _))
  · simp only [double,free_commutes,show Outer.Modulation.bracket (Outer.Modulation.shift (-k)) 0 = 0 by
      simp [Outer.Modulation.bracket],ContinuousLinearMap.zero_apply]
    exact hz _ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

def bornWave (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus)
    (P : Measure Z)) (i : Cutoff) (g : ℝ) (z : Z) := a.a.shortGreen a.s * freeNoise φ W i g z

theorem residual_test
    (hc : Checks k φ W i a r v H₀ b g c)
    (hr : 0 ≤ r) (hd : |c-1| ≤ d) (hp : 0 ≤ C)
    (hG : ∀ z, SmoothAt (Outer.Modulation.shift (-k)) (a.G z) r C) :
    ShiftTests P (fun z => liftOp a z - bornWave a φ W i g z) k r
      (4*(C*defectPrice v H₀ b d)) := by
  have ht := ((TrialBounds.prices hc ((torusOperatorMode_orthonormal 1).norm_eq_one _).le
    hr (Outer.Modulation.drift _ hr hd)).2).left hG hr hp
  have he (z) :
      a.G z * (a.bare z * (1+a.a.shortGreen a.s * freeNoise φ W i g z) - freeNoise φ W i g z) =
      liftOp a z - bornWave a φ W i g z := by
    have hh := (frozen_steps a z).2
    rw [mul_sub,mul_one,← mul_assoc] at hh
    unfold liftOp bornWave
    rw [mul_sub,mul_add,mul_one,mul_add,← mul_assoc,← mul_assoc,← congrArg (fun T => T * freeNoise φ W i g z) hh,sub_mul]
    abel
  simpa only [he] using ht

def fee (s C D E J v M R h : ℝ) :=
  differencePrice (Real.sqrt s) C E D J (E+v) v M R +
    2*(4*(Real.sqrt s)^2*J*Real.sqrt h)

def shortDelta (k : I) (S : Set Z) (Y X U : Z → Op) (z : Z) :=
  S.indicator (fun z => (pairDelta k (U z*(1+X z)) (1+X z)).re) z -
    2*(pairDelta k (U z*Y z) 1).re

theorem jet_paid
    (hQ : matrixCube Q (1/8)) (hy : a.a = matrixHeat Q hQ)
    (hi : i.ε * φ.radius < 1 / 2) (hi' : i.ε * ψ.radius < 1 / 2)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hc : ∀ l, squareSum (periodicFrequency 1 l) ≤ 128 →
      Checks l φ W i a (Real.sqrt a.S) v H₀ b g c)
    (hv : v = waveFactor φ*Real.sqrt (amplitudeSq i a.S g))
    (hd : |c-1| ≤ d) (hp : 0 ≤ C)
    (hG : ∀ l, squareSum (periodicFrequency 1 l) ≤ 128 →
      ∀ z, SmoothAt (Outer.Modulation.shift l) (a.G z) (Real.sqrt a.S) C)
    (hb : ∀ z, ‖liftOp a z‖ ≤ B)
    (hD : 0 ≤ D) (hcut : Paid P (excess D (freeNoise ψ W i g)) R)
    {S : Set Z} (hS : MeasurableSet S) :
    Paid P (shortDelta k S (bornWave a φ W i g) (liftOp a) (freeNoise ψ W i g))
      (fee a.S (jetCost ψ i g) D (4*(C*defectPrice v H₀ b d))
        (Real.sqrt (noiseCost ψ)*Real.sqrt (amplitudeSq i a.S g)/a.S*v)
        v B R ((μ).real Sᶜ)) := by
  have hr := Real.sqrt_nonneg a.S
  have he (l) (hl : squareSum (periodicFrequency 1 l) ≤ 128) :=
    residual_test a (hc l hl) hr hd hp (hG _ (negative_small _ hl))
  have hs (z) (u w : H) :
      ⟪freeNoise ψ W i g z u,w⟫_ℂ = ⟪u,freeNoise ψ W i g z w⟫_ℂ := by
    rw [freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr (ψ.sample_real W i.ε z x))]
  have hh := negative_small _ hk
  have hy' := he _ hh
  have hv' : ShiftTests P (bornWave a φ W i g) (-k) (Real.sqrt a.S) v :=
    (hc _ hh).wave
  have hx := hy'.add hv'
  simp only [sub_add_cancel] at hx
  have hw : ShiftTests P (fun z => freeNoise ψ W i g z*bornWave a φ W i g z) k
      (Real.sqrt a.S) (Real.sqrt (noiseCost ψ)*Real.sqrt (amplitudeSq i a.S g)/a.S*v) := by
    rw [hv]
    exact (waves k φ W i a (-k) hQ hy hi hh (γ:=g) rfl).multiply hQ hi' a.positive rfl
  have hf := defect_price hr hD (fun z => free_commutes (-k) ψ W i g z)
    hs hv' hx (jet_test hi' hr) hw (he _ hk) hy' hb hcut
  have ho := (Paid.hot hw hS.compl hr).mul (show (0:ℝ) ≤ 2 by norm_num)
  refine ((hf.restrict S).sub ho).mono (.of_forall fun z => ?_)
  by_cases hz : z ∈ S <;> simp [shortDelta,defectDelta,hz]

end Critical.Shield.Method.Vary.Gauge.Shot
