import Critical.TransitArcScalarComparison

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4



open Origin
local notation "H" => Origin.root N

open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}



def Tracked (μ : Measure Ω) (V : Channels Ω) (N σ r t : ℝ) (L : Coordinates.Kinetic) :=
  ∀ k, ‖plainRemainder μ V t k‖ ≤ 4*cornerCost N r t 121*weight (radiusTime t) k ∧
    ‖markedRemainder μ V σ t L k‖ ≤ σ*(4*cornerCost N r t 111*weight (radiusTime t) k)

def Speed (F : ℝ → ℂ) (N σ r t : ℝ) (k : I) (d : ℕ) :=
  DifferentiableAt ℝ F t ∧
    ‖deriv F t‖ ≤ σ*(cornerCost N r t d*weight (radiusTime t) k) + ‖F t‖/4

def Controlled (μ : Measure Ω) (Y : ℝ → Channels Ω) (N σ r t : ℝ)
    (L : Coordinates.Kinetic) :=
  ∀ k, Speed (fun z => plainRemainder μ (Y z) z k) N 1 r t k 121 ∧
    (‖plainRemainder μ (Y t) t k‖ ≤ 4*cornerCost N r t 121*weight (radiusTime t) k →
      Speed (fun z => markedRemainder μ (Y z) σ z L k) N σ r t k 111)

theorem Tracked.triples (h : Tracked μ V N σ r t L) (hn : Wide N) :
    Triples μ V N σ r t L := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hp := zero_lt_one.trans_le hn.1
  have ht := weight_pos (pos t)
  refine ⟨?_,fun k => (h k).2⟩
  intro k
  refine (h k).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (ht k).le)
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hh (by decide)))
    (by positivity)

theorem Comparison.control (h : Comparison μ U tick a₀ m N σ r y f) (hL : ‖L‖ ≤ 1)
    (hd : Each tick a₀ m r y (fun n t => Controlled μ (U n) N σ r t L)) :
    Each tick a₀ m r y (fun n t => Tracked μ (U n t) N σ r t L) := by
  have hh := h.size a₀ ⟨le_rfl,h.index⟩ r h.first ⟨le_rfl,h.order⟩
  intro j hj t ht hu k
  obtain ⟨h₁,h₂⟩ := template_initial h.wide h.positive (pos r) hL hh.1 hh.2 h.plain h.marked k
  obtain ⟨h₃,h₄⟩ := h.turns hL k
  have hp := follow k (F:=fun n z => plainRemainder μ (U n z) z k)
    h.wide zero_lt_one h.tiny h.count (by decide : 121 ≤ 122) h.mono h.first
    (fun n hn z hz he => (hd n hn z hz he k).1.1)
    (fun n hn z hz he => (hd n hn z hz he k).1.2) h₁ h₃
  have hplain : Each tick a₀ m r y (fun n z => ‖plainRemainder μ (U n z) z k‖ ≤
      4*cornerCost N r z 121*weight (radiusTime z) k) := by
    intro n hn z hz he
    simpa only [one_mul] using hp n hn z hz he
  exact ⟨hplain j hj t ht hu,follow k (F:=fun n z => markedRemainder μ (U n z) σ z L k)
    h.wide h.positive h.tiny h.count (by decide : 111 ≤ 122) h.mono h.first
    (fun n hn z hz he => ((hd n hn z hz he k).2 (hplain n hn z hz he)).1)
    (fun n hn z hz he => ((hd n hn z hz he k).2 (hplain n hn z hz he)).2) h₂ h₄ j hj t ht hu⟩

end Critical.Tangent.Cubic.Feed.Scalar
