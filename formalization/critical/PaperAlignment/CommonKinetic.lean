import PaperAlignment.CommonModeMatrix

/-! The kinetic coordinates at the same physical radius, including either strip at a boundary. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonKineticTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open Comparison MatrixSmoothing RealAxis
variable {A σ γ : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

def KineticComparison (P : ProbabilityMeasure Ω) (a b : Course (Space Ω) m)
    (i j : ℕ) (t M C γ D : ℝ) : Prop :=
  (∀ k : Grid 4, |difference (measuredMean P a i t) k - difference (measuredMean P b j t) k| ≤
    Comparison.price C γ (Real.exp t) M D k) ∧
  ∀ (L : KineticMatrix) (u v : Fin 4),
    |measuredMatrix P a i t L u v - measuredMatrix P b j t L u v| ≤
      three (Comparison.price C γ (Real.exp t) M D) u v

def CommonKinetic (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A η σ C γ M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (x x' : Trajectory.Body) (a b : Course (Space Ω) m) (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      KineticComparison P a b i j t M C γ
        (|x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem common_kinetic_of_kernel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ M in atTop,
      ∀ {q : Plan β} {m : Method q.setup} {B J A η : ℝ},
        CommonKernels W φ m B J A η hσ hu M → CommonKinetic W φ m B J A η σ C γ M := by
  obtain ⟨C,γ,hC,hγ,h⟩ := paper_common_heat_tail P hβ hσ hu
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (48/γ)] with M hT hM hg
  intro q m B J A η hk
  refine ⟨hk.1,?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨y,z,hy,hz,hk'⟩ := hk.2 x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨G,hG,ha',hs,_⟩ := ha.prepared hx hi hy
  have he' := ha.pair hb hk.1.some hx hx' he
  have hz' : z.a = matrixHeat G hG :=
    hz.symbol.trans (he'.symbol.symm.trans (hy.symbol.symm.trans ha'))
  have h₀ : z.S = y.S := by
    rw [Contact.S,Contact.S,neg_injective (hz.time.trans hy.time.symm)]
  have hl : Real.exp (-6*M) ≤ Real.exp t^2 := by
    let s := actual_schedule hk.1.some x
    exact (Real.exp_le_exp.mpr (by linarith only [s.left])).trans
      (s.bottom.trans ((ha.origin hk.1.some).2.2.1.trans
        ((a.r.first _ hi.bound).trans (Spatial.face_times hi).1)))
  have ht₀ := ht.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hM.le)
  have ht₁ : Real.exp t^2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ht₀)
  let D := |x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20)
  have h₁ : Short y hσ hu (Real.exp t) C γ := hT ha hx hi hy ht
  have h₂ : Short z hσ hu (Real.exp t) C γ := hT hb hx' hj hz ht
  have h₃ (k : Grid 4) := Comparison.scalar_comparison h₁ h₂ P hG
    (by rw [ha'];rfl) (by rw [hz'];rfl) k h₀ (Real.exp_pos t) hC hM
    (show 0 ≤ D by unfold D; positivity) hs hl ht₁
    (by rw [mul_comm];exact (div_le_iff₀ hγ).mp hg) hk'
  refine ⟨?_,fun L => Comparison.measure hy hz L P h₃⟩
  rw [measured_eq hy P,measured_eq hz P]
  exact h₃

theorem paper_common_kinetic (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
        ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ M in atTop, CommonKinetic W φ m B J A η σ C γ M := by
  filter_upwards [paper_common_both W φ hb] with B he
  intro q m d hh hd hδ A J η hη hη' σ hσ hu
  obtain ⟨C,γ,hC,hγ,h⟩ := common_kinetic_of_kernel W φ q.beta hσ hu
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [h,he q m d hh hd hδ A J η hη hη' hσ hu] with M hm hk
  exact hm hk

#print axioms paper_common_kinetic
end Critical.Shield.Reset
