import Critical.ClockBoxCharge

/-! Before summation the two signs of the crossed momentum occur with different multiplicities. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}






open Quadrature


namespace FourPoint
open Triple

variable {G : KineticMatrix} {F : Grid 4 → ℝ} {t d b X w η : ℝ} {k : Grid 4}



def table (L P R S : ℝ) :=
  10+20*L+20*P+4*R+8*S+20*L*P+12*P^2+12*L^2+6*R^2+16*S^2+
    16*L*R+28*L*S+16*P*R+28*P*S

def oriented (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  table (Twist.heatLeg G t l) (Twist.heatLeg G t k)
    (Twist.heatLeg G t (k+l)) (Twist.heatLeg G t (k-l))

theorem reflect_gap (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :
    oriented G t k (-l)-BoxSum.shape G t k (-l) = -(oriented G t k l-BoxSum.shape G t k l) := by
  simp only [oriented,table,BoxSum.shape,BoxSum.polynomial,sub_neg_eq_add,← sub_eq_add_neg,
    Twist.even]
  ring

theorem oriented_bound (r : Rule G t d) (k l : Grid 4) :
    |oriented G t k l| ≤ 216 := by
  have ha (m : Grid 4) : |Twist.heatLeg G t m| ≤ 1 :=
    cutoff_bound (arg_nonneg r.wide r.time _)
  have he (m n : Grid 4) : |Twist.heatLeg G t m*Twist.heatLeg G t n| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (ha _) (abs_nonneg _) (ha _)
  unfold oriented table
  apply abs_le.mpr
  rw [sq,sq,sq,sq]
  constructor <;> linarith only [abs_le.mp (ha k),abs_le.mp (ha l),abs_le.mp (ha (k+l)),
    abs_le.mp (he k k),abs_le.mp (he l l),abs_le.mp (he (k+l) (k+l)),
    abs_le.mp (he l k),abs_le.mp (he l (k+l)),abs_le.mp (he k (k+l)),
    abs_le.mp (ha (k-l)),abs_le.mp (he (k-l) (k-l)),abs_le.mp (he l (k-l)),abs_le.mp (he k (k-l))]


theorem price_oriented (r : Rule G t d) (hh : testSum G t b F (2*X)) (hw : |w| ≤ 1) (hη : 0 ≤ η)
    (h : ∀ l, gauss G t (1/2) l * |w*b*(F l-oriented G t k l)| ≤ η) :
    |w*(X-2*b*κ*treesRaw G k t)| ≤ 136*η+1728000*|b| *d^2 := by
  let L (l) := oriented G t k l-BoxSum.shape G t k l
  have he (l) : |L l| ≤ 432 :=
    (abs_sub _ _).trans ((add_le_add (oriented_bound r k l) (shape_bound r k l)).trans_eq (by norm_num))
  have hs : Summable (fun l => gauss G t 1 l * L l) :=
    .of_norm_bounded _ (r.ordinary.summable.mul_right 432) (fun l => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < gauss G t 1 l from Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (he l) (Real.exp_pos _).le)
  have hz : testSum G t b L 0 := by
    obtain ⟨Y,hY⟩ := (show ∃ Y, testSum G t b L Y from ⟨_,(hs.mul_left (4*b*wt G t)).hasSum⟩)
    have hu : testSum G t b L Y := hY
    have ha := hu.reflect
    have heq : Twist.sym L = fun _ => 0 := by funext l; simp [Twist.sym,L,reflect_gap]
    rw [heq] at ha
    have h₀ : Y = 0 := HasSum.unique ha (by simp; exact hasSum_zero)
    exact h₀ ▸ hu
  have hf := hh.sub hz
  rw [sub_zero] at hf
  refine price r hf hw hη ?_
  intro l
  dsimp only [L]
  rw [show F l - (oriented G t k l - BoxSum.shape G t k l) - BoxSum.shape G t k l =
    F l-oriented G t k l by ring]
  exact h l

end FourPoint
end Critical.TwoLoop.Physical.Character

