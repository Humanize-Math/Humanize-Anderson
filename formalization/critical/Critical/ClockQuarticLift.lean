import Critical.ClockQuarticPhase

/-! A short lift of each torus increment gives its real phase and a uniform weighted bound. -/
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



namespace Quartic




open AddCircle

theorem short_lift (z : UnitTorus) :
    ∃ a : Coordinates 4, (∀ i, |a i| ≤ ‖z‖) ∧ ∀ k,
      (Projection.wave k (0,z)).re = Real.cos (periodicFrequency 1 k ⬝ᵥ a) := by
  let b := torusRepresentative4 1 z
  let a (i : Fin 4) := b i - (round (b i) : ℝ)
  have hz (i : Fin 4) : (b i : AddCircle (1 : ℝ)) = z i :=
    congrFun (torusProjection4_representative 1 z) i
  have he : torusProjection4 1 a = z := by
    funext i
    have hu : (↑((round (b i) : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨round (b i), by simp [zsmul_eq_mul]⟩
    change (↑(b i - (round (b i) : ℝ)) : AddCircle (1 : ℝ)) = z i
    rw [AddCircle.coe_sub,hu,sub_zero,hz]
  refine ⟨a,?_,?_⟩
  · intro i
    have h : ‖z i‖ = |a i| := by rw [← hz,AddCircle.norm_eq];simp [a]
    rw [← h]
    exact norm_le_pi_norm z i
  intro k
  have hw : torusOperatorModeFn 1 k (torusProjection4 1 a) =
      Complex.exp (((periodicFrequency 1 k ⬝ᵥ a : ℝ) : ℂ)*Complex.I) := by
    simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,torusProjection4,
      fourier_coe_apply,div_one,periodicFrequency,gridPoint,dotProduct]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₀ : torusOperatorModeFn 1 k 0 = 1 := by simp [torusOperatorModeFn]
  rw [he] at hw
  simp only [Projection.wave,hw,h₀,map_one,one_mul,Complex.exp_ofReal_mul_I_re]

theorem spread (x : ℝ) (z : Fin 1 → UnitTorus) :
    ‖z 0‖^4 ≤ (radiusTime x)^2 * uvScaledExteriorWeight (Real.exp x) 8 z := by
  let f : Fin 2 → UnitTorus := Fin.cons 0 z
  let d := uvVertexDiameter f
  have hd : 0 ≤ d := uvVertexDiameter_nonneg _
  have hs : dist (f 1) (f 0) ≤ d :=
    Finset.le_sup' (fun p : Fin 2 × Fin 2 => dist (f p.1) (f p.2))
      (Finset.mem_univ (1,0))
  change dist (z 0) 0 ≤ d at hs
  rw [dist_zero_right] at hs
  have hh : (d/Real.exp x)^4 ≤ (1+d/Real.exp x)^8 :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 4).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide : 4 ≤ 8))
  refine (pow_le_pow_left₀ (norm_nonneg _) hs _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  exact le_of_eq (by unfold radiusTime;field_simp; ring)

def raw (x : ℝ) (z : Fin 1 → UnitTorus) (k : Grid 4) :=
  1 - Real.exp (Projection.rate k * radiusTime x)*(Projection.wave k (0,z 0)).re

def base (k : Grid 4) := squareSum (periodicFrequency 1 k)

theorem weighted (x : ℝ) (z : Fin 1 → UnitTorus) :
    ∃ D : KineticMatrix, (∀ i j, D i j = D j i) ∧
      ∀ k : Grid 4, |raw x z k - axisValue D k| ≤
        Real.exp (Projection.rate k*radiusTime x)*(34*(base k)^2*
          ((radiusTime x)^2*uvScaledExteriorWeight (Real.exp x) 8 z)) := by
  obtain ⟨a,ha,hk⟩ := short_lift (z 0)
  refine ⟨face a (radiusTime x),face_symm a _,?_⟩
  intro k
  have hq := Mass.pos x
  have ha' : squareSum a ≤ 4*‖z 0‖^2 := by
    have hu := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => sq_le_sq.mpr ((ha i).trans (le_abs_self _)))
    simpa [squareSum] using hu
  have hz : (periodicFrequency 1 k ⬝ᵥ a)^2 ≤ base k*(4*‖z 0‖^2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left ha' (squareSum_nonneg _))
  have hs := pow_le_pow_left₀ (sq_nonneg _) hz 2
  rw [raw,hk,face_axis]
  apply (phase_cost (mul_nonneg (Projection.rate_pos k) hq.le) _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change 2*((base k/8 * radiusTime x)^2+_) ≤ _
  have hb := mul_le_mul_of_nonneg_left (spread x z) (sq_nonneg (base k))
  have hc := mul_le_mul_of_nonneg_left
    (uvScaledExteriorWeight_one_le (Real.exp_pos x) 8 z) (sq_nonneg (base k*radiusTime x))
  linarith only [hs,hb,hc,sq_nonneg (base k*radiusTime x)]

end Quartic
end Character
end Critical.TwoLoop.Physical
