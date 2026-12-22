import PaperAlignment.CommonAnchorRate
import Critical.ResetFixedContinuous

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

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

def AnchorMoments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup)
    (B J R M : ℝ) : Prop :=
  ∀ {N : ℝ}, N ≤ M → M ≤ 2*N →
    ∀ (s : Gauge W φ m B M) (g : Gauge W φ m' B M) {x x' : Trajectory.Body}
      {i j : ℕ} {y z : Contact (Space Ω) β},
    Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
    Face (s.sample x) (-N/100) i → Face (g.sample x') (-N/100) j →
    Solution (s.sample x) i (-N/100) y → Solution (g.sample x') j (-N/100) z →
    StrictPrefix (s.sample x) P i (-N/100) (5*R+1) →
    StrictPrefix (g.sample x') P j (-N/100) (5*R+1) →
    ∀ (U : Reference y) (V : Reference z), U.G = V.G →
    let D := Real.exp (-N/100)*(|x.1-x'.1|+1)
    |variance (U.measureAt U.G 0) (supply P) - variance (V.measureAt V.G 0) (supply P)| ≤ D ∧
    ∀ i j, |(U.G + TwoLoop.Physical.matrix (U.modeAverage P U.G)) i j -
      (V.G + TwoLoop.Physical.matrix (V.modeAverage P V.G)) i j| ≤ D

theorem anchor_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup)
    (B J R : ℝ) (hb : β ≤ 1/100000000) (hd : m.Profiles) (hd' : m'.Profiles)
    (h : ∀ᶠ M in atTop, AnchorKernels W φ m m' B J (5*R+1) (1/100) onePos oneMax M) :
    ∀ᶠ M in atTop, AnchorMoments W φ m m' B J R M := by
  obtain ⟨C,γ,hC,hγ,hT⟩ := paper_anchor_heat_tail P q.beta onePos oneMax
  obtain ⟨A₁,c₁,hA₁,hc₁,h₁⟩ := anchored_fall W φ m B hd onePos oneMax
  obtain ⟨A₂,c₂,hA₂,hc₂,h₂⟩ := anchored_fall W φ m' B hd' onePos oneMax
  let A := max A₁ A₂
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hA : 0 ≤ A := hA₁.trans (le_max_left _ _)
  filter_upwards [h,hT,h₁,h₂,anchor_variance_rate β C A c hC hA hc,
    anchor_matrix_rate β C γ hC hγ,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (48/γ),eventually_ge_atTop (84/c)]
    with M hk hT' hF hF' hv hG hm hg hc'
  intro N hl hu s g x x' i j y z hx hx' he hi hj hy hz ht ht' U V hH D
  have hp : 0 < M := zero_lt_one.trans_le hm
  have hN : 0 < N := by linarith only [hu,hp]
  have h₀ : -N/100 ≤ -β*M := by
    linarith only [mul_le_mul_of_nonneg_right hb hp.le,hu,hN]
  have h₀' : -N/100 ≤ -((1/100)*M)/2 := by linarith only [hu]
  have hs : StripChoice W φ m B M x (s.sample x) := .inl ⟨s,rfl⟩
  have hs' : StripChoice W φ m' B M x' (g.sample x') := .inl ⟨g,rfl⟩
  obtain ⟨y',z',hy',hz',_,hK⟩ := hk.2.2 x x' _ _ _ i j hx hx' he hs hs' hi hj h₀ h₀' ht ht'
  have e₁ := hy'.unique hy
  have e₂ := hz'.unique hz
  subst y' z'
  let ρ := Real.exp (-N/100)
  have hyS : y.S = ρ^2 := by unfold ρ; rw [←hy.time]; rfl
  have hzS : z.S = ρ^2 := by unfold ρ; rw [←hz.time]; rfl
  have hρ : 0 < ρ := Real.exp_pos _
  have hL : Real.exp (-6*M) ≤ ρ^2 := by
    unfold ρ
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [hl,hN]
  have hU : ρ^2 ≤ 1 := pow_le_one₀ hρ.le
    (Real.exp_le_one_iff.mpr (by linarith only [hN]))
  have hU₀ : AnchorShort U onePos oneMax ρ C γ := hT' hs hx hi hy h₀ U
  have hV₀ : AnchorShort V onePos oneMax ρ C γ := hT' hs' hx' hj hz h₀ V
  have h₃ := (hF s hx hi hy U).relax hρ hA₁ (le_max_left A₁ A₂) (min_le_left c₁ c₂)
  have h₄ := (hF' g hx' hj hz V).relax hρ hA₂ (le_max_right A₁ A₂) (min_le_right c₁ c₂)
  have hD₀ := abs_nonneg (x.1-x'.1)
  have hD := (anchor_coarse β hm hD₀).1
  constructor
  · exact (anchor_variance hU₀ hV₀ P h₃ h₄ hρ hC hA hc hp hD hyS hzS hL
      (by rw [mul_comm];exact (div_le_iff₀ hc).mp hc') (hK U V hH)).trans (hv hu hD₀)
  intro k l
  have hh : V.heat.ω = matrixSymbol U.G := by rw [hH];rfl
  have hq (k) := anchor_scalar hU₀ hV₀ P U.cube rfl hh k (hzS.trans hyS.symm)
    hρ hC hp hD hyS hL hU (by rw [mul_comm];exact (div_le_iff₀ hγ).mp hg) (hK U V hH)
  rw [Matrix.add_apply,Matrix.add_apply,show U.G k l = V.G k l by rw [hH],
    add_sub_add_left_eq_sub]
  exact (matrix_comparison _ _ _ hq k l).trans (hG hu hD₀ k l)

end Critical.Shield.Reset
