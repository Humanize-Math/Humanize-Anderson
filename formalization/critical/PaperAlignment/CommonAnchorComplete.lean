import PaperAlignment.CommonAnchorScalar

/-! Comparison of the scaled constant mode for two arbitrary, nearby measurement matrices. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorCompleteUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

def AcrossAnchors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B A J η M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧ Nonempty (Gauge W φ m' B M) ∧
    ∀ (x x' : Trajectory.Body) (a : Course (Space Ω) m) (b : Course (Space Ω) m') (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      ∃ (y z : Contact (Space Ω) β), Solution a i t y ∧ Solution b j t z ∧
        (∃ (p : Reference y) (p' : Reference z), p.heat = y.a ∧ p'.heat = z.a ∧ p.G = p'.G) ∧
        Reference.Comparison P y z t |x.1-x'.1| η M

/-- At the final scale take η = β. For an earlier radius one may take
η fixed independently of β as soon as log r ≤ -ηM/2. -/
theorem paper_anchor_across (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
        ∀ᶠ M in atTop, AcrossAnchors W φ m m' B A J η M := by
  filter_upwards [common_available W φ hb,anchor_prices W φ hb] with B he hR
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη'
  obtain ⟨U,J',hA,hJ,hv⟩ := he q m d hh hd hδ A J
  obtain ⟨V,J'',hA',hJ',hv'⟩ := he q' m' d' hh' hd' hδ' A J
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.and (hR q m d hh hd hδ A J))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hv'.and (hR q' m' d' hh' hd' hδ' A J))
  filter_upwards [across_anchor P q q' hη hη',eventually_ge_atTop (N+1),
    eventually_ge_atTop (L+1)] with M h hm hl
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  have hv' (l : ℝ) (hl' : M-1 ≤ l) := hL l (by linarith only [hl,hl'])
  have hg := (hv M (by linarith only)).1.actual
  have hg' := (hv' M (by linarith only)).1.actual
  refine ⟨hg,hg',?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨n,y,sa,pa,hy,_⟩ :=
    ha.control (fun l h => (hv l h).1) (safe_extend hx hJ) hi ht (strict_extend hc hA)
  obtain ⟨n',z,sb,pb,hz,_⟩ :=
    hb.control (fun l h => (hv' l h).1) (safe_extend hx' hJ') hj ht (strict_extend hc' hA')
  have H := (ha.across hb hg.some hg'.some hx hx' he).1
  refine ⟨y,z,hy,hz,?_,h sa sb H hi hj pa pb hy hz ht'
    (ha.anchor (fun l h => (hv l h).2) hx ht hi hc hy)
    (hb.anchor (fun l h => (hv' l h).2) hx' ht hj hc' hz)⟩
  obtain ⟨G,hG,ha',_⟩ := ha.prepared hx hi hy
  have he' : z.a = y.a := hz.symbol.trans (H.symbol.symm.trans hy.symbol.symm)
  have hc : ∀ i j, |G i j - G i j| ≤ β/256 := by
    intro i j
    rw [sub_self,abs_zero]
    exact div_nonneg q.beta.le (by norm_num)
  let p : Reference y := ⟨G,hG,G,hG,ha',hc⟩
  exact ⟨p,p.move he',ha'.symm,ha'.symm.trans he'.symm,rfl⟩

#print axioms paper_anchor_across
end Critical.Shield.Reset
