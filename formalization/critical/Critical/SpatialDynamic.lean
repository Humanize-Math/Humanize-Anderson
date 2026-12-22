import Critical.SpatialCarry

/-! The two possible fees at a step depend only on the tested
kernel and the neighboring physical masks. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

open Classical in
def multiplier (o : Optic (Space Ω) β) (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (s d : ℝ) (z : Space Ω) (x : UnitTorus) :=
  if Discount o a W j s d z x then d else 1

def payment (o : Optic (Space Ω) β) (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (t d ξ : ℝ) (z : Space Ω) (i : ℕ) (x : UnitTorus) :=
  priceFactor o q ξ * multiplier o a W j (stepRadius t i) d z x

theorem multi (h : Channel a W₀ j w M hG) (o : Optic (Space Ω) β)
    (hs : Small s) (hd : 0 < d) (hu : d ≤ 1) (z : Space Ω) (x : UnitTorus) :
    let k := multiplier o a W₀ j s d z x
    0 < k ∧ k ≤ 1 ∧ Discount o a W₀ j s k z x := by
  dsimp only [multiplier]
  split
  · exact ⟨hd,hu,by assumption⟩
  · exact ⟨zero_lt_one,le_rfl,discount_one h o hs z x⟩

theorem step_small (h : Channel a W₀ j (Real.exp t) M hG) (i : ℕ) :
    Small (stepRadius t i) :=
  h.small.shrink (step_pos t i) ((spread t i).1.trans (width_le t i))

theorem read_next (hG : matrixCube G (1/8)) (u : UnitTorusL2) (t : ℝ) (i : ℕ) :
    readHeat hG u t i = value hG (by have := quarter_pos t i; positivity :
      0 < 4*quarterTime t i) u := by
  have he {v r : ℝ} (hv : 0 < v) (hr : 0 < r) (ht : v = r) :
      value hG hv u = value hG hr u := by subst r; rfl
  exact he _ _ (stage_eq t i)

set_option maxHeartbeats 130000 in
theorem dynamic (h : Channel a W₀ j (Real.exp t) M hG)
    (o : Optic (Space Ω) β)
    (top : Top (a.pre j) z u (Real.exp t) ξ A) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hδ : loss q (ticks a) ≤ 1/2) (hd : 0 < d) (hu : d ≤ 1)
    (hl : ∀ i ≤ l, a.τ ≤ stage t i) :
    Steps (slope o t) (cash o A) (readHeat hG u t) (payment o a W₀ j t d ξ z)
      l (initialCost o A ξ) (priceFactor o q ξ) (spillFactor o q ξ*leak q (ticks a)) := by
  refine ⟨fun i _ => (slope_pos _ _ _).le,fun i _ => slope_double _ _ _,
    fun i _ => ⟨cash_nn o q.beta hA i,cash_step o q.beta hA i⟩,
    fun i _ => finite_read _ _ _ _,h.initial o top hi hA,?_,?_⟩
  · intro i _ x
    obtain ⟨h₁,h₂,_⟩ := multi h o (step_small h i) hd hu z x
    have hc := price_nn o q ξ
    exact ⟨mul_nonneg hc h₁.le,(mul_le_of_le_one_right hc h₂).trans
      (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))⟩
  intro i hi' T hT hU x
  have hs := step_small h i
  obtain ⟨h₁,h₂,h₃⟩ := multi h o hs hd hu z x
  have hw : a.τ ≤ stepRadius t i ^ 2 := by
    have ht : a.τ ≤ quarterTime t i := hl (i+1) hi'
    rw [step_sq]
    linarith only [ht,quarter_pos t i]
  have him := h.image o u hA (hl i hi'.le)
  have he := corrected_step h hs hw (step_top t i) (quarter_pos t i) (step_sq t i)
    (spread t i).1 (spread t i).2.1 h₁ h₂ h₃ top hi hA hδ him hT hU
  rw [read_next hG u t i]
  refine le_trans he (add_le_add ?_ (cash_fee o hA t i))
  exact le_rfl

end Critical.Shield.Spatial
