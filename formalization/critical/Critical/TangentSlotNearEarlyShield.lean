import Critical.TangentSlotNearEarlyShell
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEarlyShieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat

open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2

def initialRadius (R : ℝ) := R/20000000

def initialError (γ R t : ℝ) := Real.exp (-(γ*(R/Real.exp t)))

/-- The spatial decay constant is common to the free graph estimate and the
localized comparison on the initial window. -/
structure InitialLenses (q : Plan β) where
  C : ℝ
  γ : ℝ
  pos : 0 < γ
  leg : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {R L : ℝ}, 0 < R → 1 ≤ L → C ≤ L → C ≤ R/Real.exp t →
      let a := h.contact hl ht
      (∀ z, ‖a.b.V z‖ ≤ L/a.S) →
      (∀ z x, EarlyLeg a z (markedSource a x) x (initialRadius R) (12*L^2)
        (initialError γ R t)) ∧
      ∀ {x y : UnitTorus}, dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z (u:H) = s.potentialAt l w z' (u:H)) →
      ‖a.G z (markedSource a y) - a.G z' (markedSource a y)‖ ≤ initialError γ R t/a.S

theorem initial_lenses (q : Plan β) : Nonempty (InitialLenses q) := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := early_shell q
  obtain ⟨D,ε,hD,hε,hg⟩ := twin_columns q
  let γ := min (δ/20000000) ε/2
  have hγ : 0 < γ := by unfold γ; positivity
  let L₀ := max C D
  refine ⟨⟨max C (L₀/γ),γ,hγ,?_⟩⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs R L hR hL hc hd a hV
  have h₁ := (max_le_iff.mp hc).1
  have h₂ : L₀ ≤ Real.exp (γ*(R/Real.exp t)) := by
    have hh := (div_le_iff₀' hγ).mp (max_le_iff.mp hd).2
    exact hh.trans (by linarith only [Real.add_one_le_exp (γ*(R/Real.exp t))])
  have absorb {Y b : ℝ} (hy : Y ≤ L₀) (hb : 2*γ ≤ b) :
      Y*Real.exp (-(b*(R/Real.exp t))) ≤ initialError γ R t := by
    refine (mul_le_mul_of_nonneg_right (hy.trans h₂) (Real.exp_pos _).le).trans ?_
    rw [initialError,←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ R/Real.exp t)]
  have he : 2*γ = min (δ/20000000) ε := by unfold γ;ring
  constructor
  · intro z x
    refine hf h hl ht hs z x (by unfold initialRadius;positivity) hL h₁ (hV z) ?_
    rw [show δ*(initialRadius R/Real.exp t) = δ/20000000*(R/Real.exp t) by
      unfold initialRadius; ring]
    exact absorb (le_max_left _ _) (he.le.trans (min_le_left _ _))
  intro x y hxy z z' hU
  have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  refine (hg h hl ht hs hR.le hxy hU).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (absorb (show D ≤ L₀ from le_max_right _ _) (he.le.trans (min_le_right _ _))) a.positive.le)
  rw [hy,div_eq_mul_inv (D*_),←inv_pow]
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
