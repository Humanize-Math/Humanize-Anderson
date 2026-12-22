import Critical.ClockProfileTrimTests

/-! Exact scalar equation for the backward defect, including the massive exponential. -/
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


def ground (t : ℝ) := radiusTime t*Real.exp (-(radiusTime t))

theorem ground_deriv (t : ℝ) :
    HasDerivAt ground ((2-2*radiusTime t)*ground t) t := by
  have he : HasDerivAt radiusTime (2*radiusTime t) t := by
    convert (Real.hasDerivAt_exp t).pow 2 using 1
    norm_num [radiusTime]
    ring
  convert he.mul he.neg.exp using 1
  unfold ground
  ring

def density (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) :=
  ground t*connectedEnergy r j 0 t / B r j G t

def alphaDrift (a b j v h : ℝ) := 2*a + v - 2*h*a - b*a*(6*a+j)

theorem identity_deriv {h h' b b' m m' a j v t : ℝ}
    (hb : 0 < b) (ha : a = h*m/b) (hm : m' = v+2*h*m^2)
    (hh' : h' = (2-2*t)*h) (hb' : b' = b^2*(j+8*a)) :
    ((h'*m+h*m')*b-h*m*b')/b^2 = alphaDrift a b j (h*v/b) t := by
  rw [hb',hh',hm,ha,alphaDrift]
  field_simp
  ring

theorem alpha_ground (ha : v.p.a.ω = matrixSymbol G) :
    α r j G = fun t => ground t*M r j 0 t / B r j G t := by
  ext t
  simp only [α,Mass.factor,ha,symbol_zero,freeHeatSymbol,mul_one,ground]
  ring

theorem Valid.alpha_deriv [IsProbabilityMeasure μ] (h : Valid r j)
    (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (hb : 0 < B r j G t) :
    HasDerivAt (α r j G)
      (alphaDrift (α r j G t) (B r j G t) (J r j G t) (density r j G t) (radiusTime t)) t := by
  have hm : L r j 0 t = connectedEnergy r j 0 t + 2*ground t*(M r j 0 t)^2 := by
    rw [h.energy_integral 0 (Ioo_subset_Icc_self ht),meanProduct,multiplier,ha,symbol_zero,
      freeHeatSymbol,mul_one,ground]
    ring
  have hu := ((ground_deriv t).mul (h.avg 0 ht)).div (h.scalar_deriv ht hg hb) hb.ne'
  rw [alpha_ground ha]
  convert hu using 1
  rw [alpha_ground ha]
  exact (identity_deriv (j:=J r j G t) (t:=radiusTime t) hb rfl hm rfl rfl).symm

end Critical.TwoLoop.Physical
