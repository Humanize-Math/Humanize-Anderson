import Critical.ClockTreeDelta

/-! A single spatial second moment controls every centered three-slot chord. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


def chord (Y : Legs → ℝ) (P : Grid 4 → Legs) (m : Grid 4) :=
  (Y (P m)+Y (P (-m)))/2 - Y (P 0)

def increment (x : ℝ) (P : Grid 4 → Legs) (m : Grid 4) (u : Vertices) :=
  (test x (P m) u + test x (P (-m)) u)/2 - test x (P 0) u

abbrev Tip := Fin 3 × Bool

def Second (x : ℝ) (F : Vertices → ℂ) (A : ℝ) :=
  ∀ i j : Tip, (∫ u, (radiusTime x+dist (u i) (u j)^2)*‖F u‖) ≤ A

variable {F : Vertices → ℂ} {A w C : ℝ} {P : Grid 4 → Legs} {m : Grid 4}

theorem chord_price (hc : Continuous F) (h : Second x F A) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (i j : Tip) (he : ∀ u, w * ‖increment x P m u‖ ≤ C*(radiusTime x+dist (u i) (u j)^2)) :
    w * |chord (evaluated x F) P m| ≤ C*A := by
  letI : BorelSpace Vertices := ends_borel
  have ht (l) : Integrable (fun u => test x (P l) u * F u) volume :=
    ((test_cont x _).mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hue (u : Vertices) : increment x P m u * F u =
      (test x (P m) u * F u+test x (P (-m)) u * F u)/2-test x (P 0) u*F u := by
    unfold increment
    ring
  have hi : Integrable (fun u => increment x P m u * F u) volume := by
    simp_rw [hue]
    exact (((ht m).add (ht (-m))).div_const _).sub (ht 0)
  have hi' : Integrable (fun u : Vertices => (radiusTime x+dist (u i) (u j)^2)*‖F u‖) volume :=
    ((continuous_const.add (((continuous_apply i).dist (continuous_apply j)).pow 2)).mul
      hc.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh : chord (evaluated x F) P m = (∫ u, increment x P m u * F u).re := by
    simp only [chord,evaluated,hue]
    have h₀ : Integrable (fun u => (test x (P m) u * F u + test x (P (-m)) u * F u)/2) volume :=
      ((ht m).add (ht (-m))).div_const _
    rw [integral_sub h₀ (ht 0),integral_div,
      integral_add (ht m) (ht (-m)),Complex.sub_re,Complex.div_ofNat_re,Complex.add_re]
  rw [hh]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_integral_le_integral_norm _)) hw).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i j) hC)
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono (hi.norm.const_mul _) (hi'.const_mul _) fun u => ?_
  simp only [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he u) (norm_nonneg _)

theorem chord_price_of_pair (hc : Continuous F) (h : Second x F A)
    {w₁ w₂ : ℝ} (hw : 0 ≤ w₁) (hw' : 0 ≤ w₂) (hC : 0 ≤ C)
    (i j : Tip) (R : Vertices → ℂ)
    (hR : ∀ u, w₂ * ‖R u‖ ≤ 1)
    (he : ∀ k u, test x (P k) u = Projection.read x k (u i,u j) * R u)
    (hp : ∀ p : Pair, w₁ * ‖Projection.test x m p‖ ≤ C*(radiusTime x+dist p.1 p.2^2)) :
    w₁*w₂ * |chord (evaluated x F) P m| ≤ C*A := by
  apply chord_price hc h (mul_nonneg hw hw') hC i j
  intro u
  have hu : increment x P m u = -(Projection.test x m (u i,u j) * R u) := by
    simp only [increment,he,Projection.test]
    ring
  rw [hu,norm_neg,norm_mul,mul_mul_mul_comm]
  exact (mul_le_of_le_one_right (mul_nonneg hw (norm_nonneg _)) (hR u)).trans (hp _)

end Triple
end Critical.TwoLoop.Physical.Character

