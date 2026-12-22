import PaperAlignment.CommonRecenterFactor
import Critical.ClockFrozenContact

/-! Low frequency coefficients of the free inverse depend uniformly on the measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterReadingUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonRecenterReadingSpace : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}


open RealAxis RealAxis.HeatSymbol LinearFlow LinearFlow.Meter

namespace Reference
variable {G₁ H : KineticMatrix} {ε : ℝ}


local notation "e" => torusOperatorMode 1
variable (p : Reference y)

def coefficient (t : ℝ) (G : KineticMatrix) (k : Grid 4) :=
  matrixSymbol G k + correctionSymbol t (matrixSymbol G k)

def measureAt (G : KineticMatrix) (k : Grid 4) (w : Space Ω) :=
  Meter.diagonal (e k) (coefficient y.S G k) (p.R w)

theorem measured_diagonal (hx : ‖kinetic x‖ ≤ 1/8)
    (ha : y.a.ω = matrixSymbol (Trajectory.Body.G x)) (k : Grid 4) (w : Space Ω) :
    TwoLoop.Physical.obs k (p.changed.field w) = p.measureAt (Trajectory.Body.G x) k w := by
  obtain ⟨hs,hg,he⟩ := Gauge.frozen_data (x := x) p.changed hx (show p.changed.a.ω = matrixSymbol (Trajectory.Body.G x) from ha)
  have hh := TwoLoop.Physical.Frozen.read hs hg k w
  rw [he,p.changed.arc_field] at hh
  have hr : reaction p.changed.b (radiusTime (-p.changed.s)) (kinetic x) w =
      p.changed.G w := by
    have hu := (hs.solve w).1
    have hm : screen (radiusTime (-p.changed.s)) (kinetic x) = p.changed.a.L p.changed.s := by
      ext f : 1
      apply (torusOperatorFourierBasis 1).repr.injective
      ext i
      rw [screen,harmonics_repr (shift_sum (Mass.pos _) hx),RealAxis.HeatSymbol.L,
        torusFourierMultiplier_repr,show p.changed.a.ω = matrixSymbol (Trajectory.Body.G x) from ha]
      rfl
    rw [hm] at hu
    exact hu.unique (p.changed.inverse w)
  rw [←hh,ordinary,hr,p.changed_G]
  rfl

theorem measureAt_integrable (P : ProbabilityMeasure Ω) (G : KineticMatrix) (k : Grid 4) :
    Integrable (p.measureAt G k) (supply P) := by
  have hm := (innerSL ℂ (e k)).measurable.comp (p.measurable.apply_continuousLinearMap (e k))
  have hi : Integrable (fun w => (⟪e k,p.R w (e k)⟫_ℂ).re) (supply P) := by
    refine Integrable.re (.mono' (integrable_const (‖e k‖*(y.S/(β/2)*‖e k‖)))
      hm.aestronglyMeasurable (.of_forall fun w => ?_))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((p.R w).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (p.bound w) (norm_nonneg _))) (norm_nonneg _))
  exact (hi.const_mul ((coefficient y.S G k)^2)).sub' (integrable_const (coefficient y.S G k))

theorem measureAt_change {G : KineticMatrix} (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hs : y.S ≤ 1) (he : 0 ≤ ε) (hd : ∀ i j, |G i j - H i j| ≤ ε)
    (k : Grid 4) (w : Space Ω) :
    |p.measureAt G k w - p.measureAt H k w| ≤ modeConstant β k * ε := by
  let L := coefficient y.S G k
  let R := coefficient y.S H k
  let v := Meter.entry (e k) (p.R w)
  have ht := y.positive
  have hβ := y.pos
  have hL : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have hR : 0 < matrixSymbol H k := (matrixHeat H hH).pos k
  have hm : 0 ≤ L+R := add_nonneg
    (add_nonneg hL.le (correctionSymbol_pos ht hL).le)
    (add_nonneg hR.le (correctionSymbol_pos ht hR).le)
  have hv : |v| ≤ y.S/(β/2) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (((p.R w).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (p.bound w) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,one_mul]
  have hl : |L-R| ≤ 4*ε*frequency k := (symbol_unit ht hL hR).trans (matrixSymbol_change he hd k)
  have hh : |(L+R)*v-1| ≤ 2*(2*massiveFrequency 1 k+1)/(β/2)+1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hm,abs_one]
    refine add_le_add ((mul_le_mul_of_nonneg_left hv hm).trans ?_) le_rfl
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (half_pos hβ).le
    rw [add_mul,two_mul]
    exact add_le_add (symbol_size hG ht hs k) (symbol_size hH ht hs k)
  change |(L^2*v-L)-(R^2*v-R)| ≤ _
  rw [show (L^2*v-L)-(R^2*v-R)=(L-R)*((L+R)*v-1) by ring,abs_mul]
  refine (mul_le_mul hl hh (abs_nonneg _) ((abs_nonneg _).trans hl)).trans_eq ?_
  unfold modeConstant
  ring

end Reference
end Critical.Shield.Reset
