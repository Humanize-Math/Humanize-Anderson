import Critical.ClockWickPinnedTests

/-! The covariance pinning gives a first approximation to the density before the second-order expansion. -/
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


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]



namespace Pin


theorem density_coarse (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hs : Stationary μ (r.field j t) t)
    (he : ∀ k, covariance μ (r.field j t) 0 (-k) = covariance μ (r.field j t) 0 k)
    (h : Valid r j) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hp : 0 < r.profile j t)
    (q : Rule G (radiusTime t) d) (hu : radiusTime t ≤ d) :
    |density r j G t - 2*κ| ≤ 5000*d + 10*(Mean.pairCost μ (r.field j t) t / r.profile j t) := by
  let R := Mean.pairCost μ (r.field j t) t / r.profile j t
  have hn (k : Grid 4) : Stable.damp G k t * |modeRatio r j t k - 1| ≤ R :=
    (normalized hi hs q.wide hp he k).1
  have hr : 0 ≤ R := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hn 0)
  have he' (k : Grid 4) : |modeRatio r j t k - 1| ≤ R*Real.exp (arg G (radiusTime t) k/2) := by
    have hh := hn k
    rw [Stable.damp,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [arg_nonneg q.wide (Mass.pos t) k])) hr)
  have h₀ := (q.main le_rfl one_le_two).add
    (q.loss (Y:=fun k => modeRatio r j t k - 1) hr he')
  simp only [one_pow,div_one,add_zero] at h₀
  let f (k : Grid 4) := gauss G (radiusTime t) 1 k*modeRatio r j t k
  have h₁ : Approx (wt G (radiusTime t)) f κ (2000*d+5*R) := by
    convert h₀ using 1
    ext k
    unfold f
    ring
  let V := wt G (radiusTime t)*(∑' k, f k)
  have h₂ : |V-κ| ≤ 2000*d+5*R := h₁.error
  rw [h.density_eq ht ha q.positive (div_pos hp q.positive)]
  let E := Real.exp (-(2*radiusTime t))
  have hz : 0 < E := Real.exp_pos _
  have hx : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [Mass.pos t])
  change |2*E*V-2*κ| ≤ 5000*d+10*R
  rw [show 2*E*V-2*κ = 2*E*(V-κ)-2*(1-E)*κ by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*E),abs_mul,abs_of_pos κ_pos,
    abs_of_nonneg (by linarith only [hx] : 0 ≤ 2*(1-E))]
  have hh : 1-E ≤ 2*radiusTime t := by unfold E;linarith only [Real.add_one_le_exp (-(2*radiusTime t))]
  linarith only [hh,h₂,mul_le_mul_of_nonneg_right hx (abs_nonneg (V-κ)),hu,
    mul_le_mul_of_nonneg_left κ_le (sub_nonneg.mpr hx),q.step]

def bulk (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) :=
  amplitude r j t + κ * B r j G t

def bulkRate (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) :=
  -2*radiusTime t*amplitude r j t + 2*(amplitude r j t)^2 +
    (density r j G t-2*κ)*B r j G t + κ*(flux r j t / Real.sqrt G.det)

theorem bulk_deriv (h : Valid r j) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hb : 0 < B r j G t) :
    HasDerivAt (bulk r G j) (2*bulk r G j t+bulkRate r G j t) t := by
  have hm : L r j 0 t = connectedEnergy r j 0 t + 2*ground t*(M r j 0 t)^2 := by
    rw [h.energy_integral 0 (Ioo_subset_Icc_self ht),meanProduct,Mass.multiplier,ha,symbol_zero,
      freeHeatSymbol,mul_one,ground]
    ring
  have hh := ((ground_deriv t).mul (h.avg 0 ht)).add
    (((h.flux_deriv ht).div_const (Real.sqrt G.det)).const_mul κ)
  convert hh using 1
  rw [hm,bulk,bulkRate,density,sub_mul,div_mul_cancel₀ _ hb.ne']
  change 2*(ground t*M r j 0 t + κ*B r j G t) +
    (-2*radiusTime t*(ground t*M r j 0 t) + 2*(ground t*M r j 0 t)^2 +
    (ground t*connectedEnergy r j 0 t-2*κ*B r j G t)+_) = _
  ring

end Pin
end Character
end Critical.TwoLoop.Physical
