import PaperAlignment.CommonFaceFourier
import PaperAlignment.CommonFaceTail
import Critical.ResetFixedContinuous

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance faceMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing

open Comparison ProbabilityTheory
variable {R : ℝ} {x' : Trajectory.Body}
local notation "onePos" => (zero_lt_one : (0:ℝ) < 1)
local notation "oneMax" => (le_rfl : (1:ℝ) ≤ 1)


def FaceMoments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup)
    (B J A η E M : ℝ) : Prop :=
  ∀ {x x' : Trajectory.Body} {a : Course (Space Ω) m} {b : Course (Space Ω) m'}
      {t : ℝ} {i j : ℕ} {y z : Contact (Space Ω) β},
    Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
    StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
    Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
    StrictPrefix a P i t A → StrictPrefix b P j t A →
    Solution a i t y → Solution b j t z →
    ∀ (U : Reference y) (V : Reference z), U.G = V.G →
    let D := facePrice E η (Real.exp t) M |x.1-x'.1|
    |variance (U.measureAt U.G 0) (supply P) - variance (V.measureAt V.G 0) (supply P)| ≤ D ∧
    ∀ i j, |(U.G + TwoLoop.Physical.matrix (U.modeAverage P U.G)) i j -
      (V.G + TwoLoop.Physical.matrix (V.modeAverage P V.G)) i j| ≤ D


theorem paper_face_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
        ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ M in atTop, FaceMoments W φ m m' B J A η E M := by
  filter_upwards [paper_anchor_kernels W φ hb,paper_anchor_covariance_tail (β := β) W φ]
    with B he hv
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη'
  obtain ⟨C,γ,hC,hγ,hT⟩ := paper_anchor_heat_tail P q.beta onePos oneMax
  obtain ⟨A₁,c₁,hA₁,hc₁,h₁⟩ := hv q m d.profiles hd onePos oneMax
  obtain ⟨A₂,c₂,hA₂,hc₂,h₂⟩ := hv q' m' d'.profiles hd' onePos oneMax
  let L := max A₁ A₂
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hL : 0 ≤ L := hA₁.trans (le_max_left _ _)
  obtain ⟨F,hF,hG⟩ := face_matrix_rate β C hC
  let E := 2^12*(4*C*anchorConstant β)+2*L
  refine ⟨max E F,hF.trans (le_max_right _ _),?_⟩
  filter_upwards [he q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη' onePos oneMax,
    hT,h₁,h₂,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (48/γ),eventually_ge_atTop (84/c)]
    with M hk hT' hF₁ hF₂ hm hg hc'
  intro x x' a b t i j y z hx hx' he hs hs' hi hj h₀ h₀' ht ht' hy hz U V hH D
  have hp : 0 < M := zero_lt_one.trans_le hm
  obtain ⟨y',z',hy',hz',_,hK⟩ := hk.2.2 x x' _ _ _ i j hx hx' he hs hs' hi hj h₀ h₀' ht ht'
  have e₁ := hy'.unique hy
  have e₂ := hz'.unique hz
  subst y' z'
  let r := Real.exp t
  have hyS : y.S = r^2 := by unfold r; rw [←hy.time]; rfl
  have hzS : z.S = r^2 := by unfold r; rw [←hz.time]; rfl
  have hr : 0 < r := Real.exp_pos _
  have hB : Real.exp (-6*M) ≤ r^2 := by
    let s := actual_schedule hk.1.some x
    exact (Real.exp_le_exp.mpr (by linarith only [s.left])).trans
      (s.bottom.trans ((hs.origin hk.1.some).2.2.1.trans
        ((a.r.first _ hi.bound).trans (Spatial.face_times hi).1)))
  have ht₀ := h₀.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) hp.le)
  have hU : r^2 ≤ 1 := pow_le_one₀ hr.le (Real.exp_le_one_iff.mpr ht₀)
  have hU₀ : AnchorShort U onePos oneMax r C γ := hT' hs hx hi hy h₀ U
  have hV₀ : AnchorShort V onePos oneMax r C γ := hT' hs' hx' hj hz h₀ V
  have h₃ := (hF₁.2 hs hx hi hy h₀ U).relax hr hA₁ (le_max_left A₁ A₂) (min_le_left c₁ c₂)
  have h₄ := (hF₂.2 hs' hx' hj hz h₀ V).relax hr hA₂ (le_max_right A₁ A₂) (min_le_right c₁ c₂)
  have hD₀ := abs_nonneg (x.1-x'.1)
  have hD := (face_input β η M hD₀).1
  have hc₀ : 84 ≤ c*M := by rw [mul_comm];exact (div_le_iff₀ hc).mp hc'
  have hg₀ : 48 ≤ γ*M := by rw [mul_comm];exact (div_le_iff₀ hγ).mp hg
  constructor
  · exact (anchor_variance hU₀ hV₀ P h₃ h₄ hr hC hL hc hp hD hyS hzS hB hc₀
      (hK U V hH)).trans ((face_variance_rate β L hC hL hm hη'
        ((by norm_num : (1:ℝ) ≤ 84).trans hc₀) hD₀).trans (face_price_mono (le_max_left E F) hD₀))
  intro k l
  have hh : V.heat.ω = matrixSymbol U.G := by rw [hH];rfl
  have hq (k) := anchor_scalar hU₀ hV₀ P U.cube rfl hh k (hzS.trans hyS.symm)
    hr hC hp hD hyS hB hU hg₀ (hK U V hH)
  rw [Matrix.add_apply,Matrix.add_apply,show U.G k l = V.G k l by rw [hH],
    add_sub_add_left_eq_sub]
  exact (matrix_comparison _ _ _ hq k l).trans ((hG hm hη'
    ((by norm_num : (1:ℝ) ≤ 48).trans hg₀) hD₀ k l).trans (face_price_mono (le_max_right E F) hD₀))

end Critical.Shield.Reset
