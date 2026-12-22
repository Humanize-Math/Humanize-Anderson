import PaperAlignment.CommonRadius
import PaperAlignment.CommonComplete

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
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


open MatrixSmoothing

def CommonEntries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A J M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
    ∀ (x x' : Trajectory.Body) (a b : Course (Space Ω) m) (t : ℝ) (i j : ℕ),
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      ∃ (y z : Contact (Space Ω) β) (n n' : ℝ) (sa : Schedule W a n M)
        (sb : Schedule W b n' M), Solution a i t y ∧ Solution b j t z ∧
          Paid W a n i ∧ Paid W b n' j ∧
          ∀ (σ : ℝ) (hσ : 0 < σ) (hu : σ ≤ 1) (p : UnitTorus × UnitTorus),
            (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
              Real.exp t^2*|x.1-x'.1| * (heatConstant σ/β)^2 +
              sb.insertionMean y z hσ hu p j + sa.insertionMean y z hσ hu p i

theorem paper_common_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      β ≤ 10*q.δ → q.δ ≤ β → ∀ A J : ℝ,
        ∀ᶠ M in atTop, CommonEntries W φ m B A J M := by
  filter_upwards [common_available W φ hu] with B he
  intro q m d hh hd hδ A J
  obtain ⟨U,J',hA,hJ,hv⟩ := he q m d hh hd hδ A J
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  filter_upwards [eventually_ge_atTop (N+1)] with M hm
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  have hg := (hv M (by linarith only)).actual
  refine ⟨hg,?_⟩
  intro x x' a b t i j hx hx' he ha hb hi hj ht hc hc'
  obtain ⟨n,y,sa,pa,hy,_⟩ :=
    ha.control hv (safe_extend hx hJ) hi ht (strict_extend hc hA)
  obtain ⟨n',z,sb,pb,hz,_⟩ :=
    hb.control hv (safe_extend hx' hJ) hj ht (strict_extend hc' hA)
  exact ⟨y,z,n,n',sa,sb,hy,hz,pa,pb,fun σ hσ hu p =>
    (ha.pair hb hg.some hx hx' he).kernel_mean hσ hu sa sb hy hz p⟩

theorem Common.initial_entries (h : Common a b D)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a 0 t y) (hz : Solution b 0 t z)
    (σ : ℝ) (hσ : 0 < σ) (hu : σ ≤ 1) (p : UnitTorus × UnitTorus) :
    (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
      Real.exp t^2*D*(heatConstant σ/β)^2 := by
  simpa [Schedule.insertionMean] using h.kernel_mean hσ hu sa sb hy hz p

#print axioms paper_common_entries
#print axioms Common.initial_entries
#print axioms MatrixSmoothing.operated_symbol
#print axioms MatrixSmoothing.operated_heat

end Critical.Shield.Reset
