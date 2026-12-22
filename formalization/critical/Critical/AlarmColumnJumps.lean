import Critical.AlarmColumnChanges
import Critical.AlarmTransportLocal

/-! Removing the diagonal and the central slot at an insertion costs
only the change in the two-point marginal and the size of the two
variance masses. Both sides use the same physical time. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance colJumpsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


namespace Mass
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V U : Z → UnitTorusOperator}

theorem projected_changes {x κ C A b c : ℝ} (e : PointChange μ V U x κ A)
    (d : SpatialCost κ C) (h : Observable V) (g : Observable U)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hv : coeff (twoAt μ V b x) 0 = 0) (hu : coeff (twoAt μ U c x) 0 = 0)
    (a : RealAxis.HeatSymbol) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) :
    volumeCost (twoAt μ V b x - twoAt μ U c x) ≤ 2*C*A ∧
    volumeCost (threeAt μ V a b x x - threeAt μ U a c x x) ≤ radiusTime x * ((C^2+12*C)*A) := by
  obtain ⟨h₂,h₃⟩ := e.bounds μ d h g
  have hd : coeff (diagonal x) 0 = 1 := by
    have he : coeff (diagonal x) 0 = (fog x 0:ℂ) := coeff_diagonal _ _
    simpa [fog,frequency,squareSum,periodicFrequency,gridPoint] using he
  rw [twoAt,diagonalError,coeff,inner_sub_right,inner_smul_right,← coeff,← coeff,hd,
    mul_one,sub_eq_zero] at hv hu
  have hh : |b-c| ≤ C*A := by
    have hm := (coeff_le _ 0).trans h₂.size
    rw [coeff,inner_sub_right,← coeff,← coeff,hv,hu,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] at hm
    exact hm
  constructor
  · have he : twoAt μ V b x - twoAt μ U c x =
        (covariant μ V x - covariant μ U x) + ((c-b:ℝ):ℂ) • diagonal x := by
      rw [twoAt,twoAt,diagonalError,diagonalError,Complex.ofReal_sub,sub_smul]
      abel
    rw [he]
    refine (volumeCost_add_le _ _).trans ?_
    rw [volumeCost_smul,diagonal_cost,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    linarith only [hh,h₂.size]
  · have he : threeAt μ V a b x x - threeAt μ U a c x x =
        (connectedThird μ V x - connectedThird μ U x) +
          ((c^2-b^2:ℝ):ℂ) • slot a x x := by
      rw [threeAt,threeAt,Complex.ofReal_sub,sub_smul]
      abel
    rw [he]
    refine (volumeCost_add_le _ _).trans ?_
    rw [volumeCost_smul,Complex.norm_real,Real.norm_eq_abs,sq_sub_sq,abs_mul,abs_sub_comm]
    have hm : |c+b| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hb,hc])
    have h₄ := mul_le_mul (mul_le_mul hm hh (abs_nonneg _) zero_le_two)
      (slot_cost a hG ha x x) (volumeCost_pos _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hh))
    linarith only [h₄,h₃]

end Mass

namespace Visit.Retained
variable (r : v.Retained)

theorem observable (h : v.p.Origin W φ L B) {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Mass.Observable (r.field j x) := by
  have hd := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  exact ⟨r.measurable_field h.regular hj hx unitVector,
    ⟨_,r.bound_field h.regular hj hc hd hx⟩,fun z => r.field_symm h hj hx z unitVector unitVector⟩

def Change (j : ℕ) (κ A : ℝ) :=
  PointChange (law P : Measure (Space Ω))
    (r.field (j+1) (r.logRadius (j+1))) (r.field j (r.logRadius (j+1))) (r.logRadius (j+1)) κ A

theorem jump_anchored (h : v.p.Origin W φ L B) {l : ℕ} (hl : l < r.k)
    {κ C A : ℝ} (d : SpatialCost κ C) (e : r.Change l κ A)
    (hb : |r.profile (l+1) (r.logRadius (l+1))| ≤ 1)
    (hc : |r.profile l (r.logRadius (l+1))| ≤ 1) :
    r.pairCorrection l ≤ 2*C*A ∧ r.cubicCorrection l ≤ (C^2+12*C)*A := by
  obtain ⟨G,hG,_,hs⟩ := h.reference l
  obtain ⟨h₂,h₃⟩ := projected_changes e d
    (r.observable h hl (r.outgoing hl)) (r.observable h hl.le (r.incoming hl)) hb hc
    (r.project_same h hl (r.outgoing hl) _).1 (r.project_same h hl.le (r.incoming hl) _).1
    v.p.a hG (by rw [hs]; rfl)
  exact ⟨h₂,(div_le_iff₀ (Mass.pos _)).mpr (h₃.trans_eq (mul_comm _ _))⟩

end Visit.Retained
end Critical.Shield.Alarm
