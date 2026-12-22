import Critical.ClockCubicTrees
import Critical.ClockQuadratureError

/-! The measured cubic source in the normalized lattice coordinates. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}





/-- Component of the cubic tensor with one constant leg and one opposite pair. -/
def thirdRatio (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  Mass.component μ (r.field j t) k / (radiusTime t * (r.profile j t)^2)

variable [IsProbabilityMeasure μ]

theorem Valid.third_sum (h : Valid r j)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    HasSum (fun k => multiplier v.p.a t k * Mass.component μ (r.field j t) k)
      (triple μ (r.field j t) v.p.a t) := by
  obtain ⟨B,hb,hu⟩ := h.bounded
  have hc := Mass.pos (r.logRadius (j+1))
  have hd := s.pos
  exact triple_sum μ v.p.a t (r.measurable_field h.regular h.index ht unitVector)
    (by unfold Visit.Retained.fieldCost; positivity) (r.bound_field h.regular h.index hb hu ht)

theorem Valid.third_eq (h : Valid r j)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (hb : 0 < B r j G t) :
    J r j G t = 4*Real.exp (-(radiusTime t))*
      (Quadrature.wt G (radiusTime t) * ∑' k,
        Quadrature.gauss G (radiusTime t) 1 k * thirdRatio r j t k) := by
  have h₀ : 0 < r.profile j t := (div_pos_iff_of_pos_right hg).mp hb
  have he := ((h.third_sum ht).mul_left 2).div_const (Real.sqrt G.det*(B r j G t)^2)
  rw [J,← he.tsum_eq,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h₁ : freeHeatSymbol (radiusTime t) (v.p.a.ω k) =
      Real.exp (-(radiusTime t))*Quadrature.gauss G (radiusTime t) 1 k := by
    rw [freeHeatSymbol,ha,matrixSymbol,Quadrature.gauss,Quadrature.arg,← Real.exp_add]
    congr 1
    ring
  have hp := Mass.pos t
  rw [multiplier,h₁,thirdRatio,Quadrature.wt,B]
  field_simp
  ring

end Critical.TwoLoop.Physical

