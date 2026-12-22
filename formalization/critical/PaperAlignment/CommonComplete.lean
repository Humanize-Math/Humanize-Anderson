import PaperAlignment.CommonChoice
import Critical.SpatialKernelGauge
import Critical.TransitArcReadyGrid
import Critical.MeanBasis
import FixedMass.Talenti

/-! Common radius on the physical strip, with both choices at integer
boundaries. Only the two deterministic scalar caps are required. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Alarm.OffBall Alarm.OffBall.Source

theorem common_available (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J : ℝ, ∃ U J' : ℝ, A ≤ U ∧ J ≤ J' ∧
        ∀ᶠ M in atTop, Available W φ m B J' U M := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Gauge.exists_large (β := β) W φ,
    OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),eventually_gt_atTop (0:ℝ)]
    with B hg hc hb
  intro q m d hh hd hδ A J
  obtain ⟨l,he,hi⟩ := ((Shield.Spatial.all_scarce W φ m 2 (by norm_num) d hh hb hc hδ hu hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  obtain ⟨R,hR⟩ := hi.exists
  obtain ⟨J',hJ,ha,hj⟩ := (hR.and ((Vary.large_height φ (rateAt l) q.beta (A/4)).and
    (eventually_ge_atTop J))).exists
  refine ⟨(rateAt l).height φ β J',J',by linarith only [ha],hj,?_⟩
  refine ready_grid (hg q m hd) (he J') ?_
  filter_upwards [hJ] with M hm
  intro v x hx
  exact (hm _ (v.at_length x) (v.valid hx)).reliable

theorem safe_extend {J' : ℝ} (h : Trajectory.Body.Safe β J M x) (hj : J ≤ J') :
    Trajectory.Body.Safe β J' M x :=
  ⟨h.toInside,h.bound.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (sq_nonneg _)),h.clock,h.small⟩

theorem strict_extend {A U : ℝ} (h : StrictPrefix a P i t A) (ha : A ≤ U) :
    StrictPrefix a P i t U := fun l hl s hs ht =>
  (h l hl s hs ht).trans_le (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)

def CommonScalars (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A J η M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (x x' : Trajectory.Body) (a b : Course (Space Ω) m) (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      ∃ (y z : Contact (Space Ω) β), Solution a i t y ∧ Solution b j t z ∧
        Screen.Near y.a β ∧ Screen.Near z.a β ∧
        ScalarGap P a b i j t |x.1-x'.1| η M y z

/-- At the final scale take η = β. For an earlier radius one may take
η fixed independently of β as soon as log r ≤ -ηM/2. -/
theorem paper_common_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
        ∀ᶠ M in atTop, CommonScalars W φ m B A J η M := by
  filter_upwards [common_available W φ hu] with B he
  intro q m d hh hd hδ A J η hη hη'
  obtain ⟨U,J',hA,hJ,hv⟩ := he q m d hh hd hδ A J
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  filter_upwards [scalar_comparison P q hη hη',eventually_ge_atTop (N+1)] with M h hm
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  have hg := (hv M (by linarith only)).actual
  refine ⟨hg,?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨n,y,sa,pa,hy,hn,hu,hu'⟩ :=
    ha.control hv (safe_extend hx hJ) hi ht (strict_extend hc hA)
  obtain ⟨n',z,sb,pb,hz,hn',hv,hv'⟩ :=
    hb.control hv (safe_extend hx' hJ) hj ht (strict_extend hc' hA)
  exact ⟨y,z,hy,hz,hn,hn',h sa sb (ha.pair hb hg.some hx hx' he)
    hi hj pa pb hy hz hn ht' hu hv hu' hv'⟩

theorem constructed_common_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      β ≤ 10*q.δ ∧ q.δ ≤ β ∧ m.ReadyBasis φ (2+1) B ∧
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
        ∀ᶠ M in atTop, CommonScalars W φ m B A J η M := by
  filter_upwards [paper_common_scalar W φ hu] with B he
  obtain ⟨q,m,hd,hδ,_,_,_,_,_,hh,_,hb,_,⟨d⟩,_⟩ :=
    Method.common_basis φ 2 B (fun _ : Fin 1 => pulse φ) (Density.normalize φ)
      (g := β) (M := 24) (K := 1) (C := 1) (H := 104)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one (by norm_num)
  exact ⟨q,m,hd,hδ,hb,he q m d (by linarith only [hh]) hd hδ⟩

#print axioms constructed_common_scalar
end Critical.Shield.Reset
