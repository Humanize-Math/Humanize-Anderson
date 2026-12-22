import PaperAlignment.CommonCovBound

/-! The variance coordinates at the same physical radius, including either strip at a boundary. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonVarianceTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def CommonVariance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A η σ C L γ M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (x x' : Trajectory.Body) (a b : Course (Space Ω) m) (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      |measuredVariance P a i t - measuredVariance P b j t| ≤ variancePrice C L γ (Real.exp t) M
        (|x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20))

theorem paper_common_variance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
        ∃ C L γ : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 < γ ∧ ∀ᶠ M in atTop,
          CommonVariance W φ m B J A η σ C L γ M := by
  filter_upwards [paper_common_both W φ hb,paper_common_covariance_tail (β := β) W φ] with B he ht
  intro q m d hh hd hδ A J η hη hη' σ hσ hu
  obtain ⟨C,c,hC,_,hf⟩ := paper_common_heat_tail P q.beta hσ hu
  obtain ⟨L,γ,hL,hγ,h⟩ := ht q m d.profiles hd hσ hu
  refine ⟨C,L,γ,hC,hL,hγ,?_⟩
  filter_upwards [h,hf,he q m d hh hd hδ A J η hη hη' hσ hu,
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (84/γ)] with M hV hT hk hM hg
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
  let D := |x.1-x'.1| * (heatConstant σ/β)^2 + 2*Real.exp (-(η*M)/20)
  have h₁ : Short y hσ hu (Real.exp t) C c := hT ha hx hi hy ht
  have h₂ : Short z hσ hu (Real.exp t) C c := hT hb hx' hj hz ht
  have hf₁ := hV.2 ha hx hi hy ht
  have hf₂ := hV.2 hb hx' hj hz ht
  exact variance_bound h₁.bounded h₂.bounded P
    (by rw [ha'];exact TwoLoop.Physical.symbol_zero)
    (by rw [hz'];exact TwoLoop.Physical.symbol_zero)
    hy hz hf₁ hf₂ (Real.exp_pos t) hC hL hγ hM
    (show 0 ≤ D by unfold D; positivity) hs (h₀.trans hs) hl
    (by rw [mul_comm];exact (div_le_iff₀ hγ).mp hg) hk'

#print axioms paper_common_variance
end Critical.Shield.Reset
