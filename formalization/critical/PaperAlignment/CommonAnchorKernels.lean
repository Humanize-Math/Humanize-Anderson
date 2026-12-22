import PaperAlignment.CommonAnchorComparison

/-! The full comparison of the two schemes at an arbitrary common reference. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorKernelsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing RealAxis
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

def AnchorKernels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B J A η : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧ Nonempty (Gauge W φ m' B M) ∧
    ∀ (x x' : Trajectory.Body) (a : Course (Space Ω) m) (b : Course (Space Ω) m') (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      ∃ y z : Contact (Space Ω) β, Solution a i t y ∧ Solution b j t z ∧
        (∃ (U : Reference y) (V : Reference z), U.heat = y.a ∧ V.heat = z.a ∧ U.G = V.G) ∧
        ∀ (U : Reference y) (V : Reference z), U.G = V.G → ∀ p : UnitTorus × UnitTorus,
          (∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P) ≤
            Real.exp t^2*(|x.1-x'.1| * (heatConstant (σ/2)/β)^2 + 2*Real.exp (-(η*M)/20))

theorem paper_anchor_kernels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1),
        ∀ᶠ M in atTop, AnchorKernels W φ m m' B J A η hσ hu M := by
  filter_upwards [actual_prices W φ hb,anchor_heat_prices W φ hb] with B he hR
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη' σ hσ hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((he q m d hh hd hδ A J hσ hu).and
    (hR q m d hh hd hδ A J hσ hu))
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((he q' m' d' hh' hd' hδ' A J hσ hu).and
    (hR q' m' d' hh' hd' hδ' A J hσ hu))
  filter_upwards [eventually_ge_atTop (N+1),eventually_ge_atTop (L+1),
    across_anchor_comparison P q q' hσ hu hη hη'] with M hm hl hk
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  have hv' (l : ℝ) (hl' : M-1 ≤ l) := hL l (by linarith only [hl,hl'])
  have hg := (hv M (by linarith only)).1.1
  have hg' := (hv' M (by linarith only)).1.1
  refine ⟨hg,hg',?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨y,n,hy⟩ := ha.prices (fun l h => (hv l h).1) hx ht hi hc
  obtain ⟨z,n',hz⟩ := hb.prices (fun l h => (hv' l h).1) hx' ht hj hc'
  have H := (ha.across hb hg.some hg'.some hx hx' he).1
  refine ⟨y,z,hy.solution,hz.solution,?_,?_⟩
  · obtain ⟨G,hG,ha',_⟩ := hy.ready
    have he' : z.a = y.a := hz.solution.symbol.trans (H.symbol.symm.trans hy.solution.symbol.symm)
    have hc : ∀ i j, |G i j - G i j| ≤ β/256 := by
      intro i j
      rw [sub_self,abs_zero]
      exact div_nonneg q.beta.le (by norm_num)
    let p : Reference y := ⟨G,hG,G,hG,ha',hc⟩
    exact ⟨p,p.move he',ha'.symm,ha'.symm.trans he'.symm,rfl⟩
  intro U V hH
  have heq {G H : KineticMatrix} (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
      (h : G = H) : matrixHeat G hG = matrixHeat H hH := by subst H; rfl
  exact hk hy hz H ht' (ha.anchor_heat (fun l h => (hv l h).2) hx ht hi hc)
    (hb.anchor_heat (fun l h => (hv' l h).2) hx' ht hj hc') U V (heq U.cube V.cube hH)

#print axioms paper_anchor_kernels
end Critical.Shield.Reset
