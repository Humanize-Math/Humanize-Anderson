import Critical.ClockQuarticModel

/-! The fourth-order remainder obeys a stable comparison at each frequency. -/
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








open Shield.Method.WickPrefix

def state (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  observed G k t (fun m => M r j m t)

def rate (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  observed G k t (fun m => L r j m t)

theorem observed_sub (G : KineticMatrix) (k : Grid 4) (t : ℝ) (f g : Grid 4 → ℝ) :
    observed G k t (fun m => f m - g m) = observed G k t f - observed G k t g := by
  have he : matrix (fun m => f m-g m) = matrix f-matrix g := by
    ext i j
    simp only [matrix,Matrix.of_apply,Matrix.sub_apply,Critical.Coordinates.extract,diff]
    split <;> ring
  have hf : axisValue (matrix f-matrix g) k = axisValue (matrix f) k - axisValue (matrix g) k := by
    simp only [axisValue,matrixForm,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [observed,he,hf,Stable.seminorm]
  ring

theorem state_equation (h : Valid r j) (hG : matrixCube G (1/8)) (k : Grid 4) (t u : ℝ)
    (ht : t ≤ r.logRadius (j+1))
    (hf : ∀ s ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
      |rate r G k j s| ≤ threshold N (r.logRadius 0) s) :
    Stable.Equation (state r G k j) (1/1000000000000) (tiny N^736) 1 (r.logRadius 0) u
      (r.logRadius j) t := by
  let D := (2:ℝ) • G
  constructor
  · have hh := ((h.cont 0).1.sub (h.cont k).1).sub (h.kinetic_cont k)
    exact ((Stable.seminorm_cont hh D k).div_const ((1+axisValue G k)^2)).mono
      (Icc_subset_Icc le_rfl ht)
  intro x hx
  have hy : x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.1,hx.2.trans_le ht⟩
  have hd := ((h.avg 0 hy).sub (h.avg k hy)).sub (h.kinetic_derivative k hy)
  refine ⟨Stable.multiplier D k x,rate r G k j x,?_,?_,?_⟩
  · have hh := (Stable.seminorm_deriv hd D k).div_const ((1+axisValue G k)^2)
    rw [add_div,mul_div_assoc] at hh
    exact hh
  · have he : arg D (radiusTime x) k = 2*arg G (radiusTime x) k := by
      simp only [D,arg,matrixForm,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,
        mul_left_comm (radiusTime x) (2:ℝ)]
    rw [Stable.multiplier,he]
    linarith only [arg_nonneg hG (Mass.pos x) k]
  have hh := hf x hy
  unfold WickPrefix.threshold at hh
  simp only [Stable.weight,neg_one_mul,one_mul]
  linarith only [hh,abs_nonneg (rate r G k j x),Real.exp_pos (-(u-x))]

theorem state_compare (hn : 0 < N) (hG : matrixCube G (1/8)) (k : Grid 4)
    (hv : ∀ j ≤ r.k, Valid r j)
    (ha : r.k * (2000000000000/N^4) ≤ tiny N^736)
    (hi : |state r G k 0 (r.logRadius 0)| ≤ 1/2000000000000)
    (hj : ∀ j < r.k, let x := r.logRadius (j+1)
      |state r G k (j+1) x-state r G k j x| ≤ 1/N^4)
    (hf : ∀ j ≤ r.k, ∀ s ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
      |rate r G k j s| ≤ threshold N (r.logRadius 0) s) (u : ℝ) :
    ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), t ≤ u →
      1000000000000*|state r G k j t| ≤
        tiny N^736 + Real.exp (-(t-r.logRadius 0)) + Real.exp (-(u-t)) := by
  have hh := tiny_pos hn
  have hw : Stable.Run (state r G k) r.logRadius r.k (1/1000000000000)
      (tiny N^736) 1 (r.logRadius 0) u (1/N^4) := by
    refine ⟨by positivity,by norm_num,zero_lt_one,le_rfl,r.ordered,
      fun j h t ht _ => state_equation (hv j h) hG k t u ht.2 (hf j h),by positivity,?_,?_,?_⟩
    · rw [div_eq_mul_inv] at ha
      rw [one_div]
      linarith only [ha]
    · intro j h _
      rw [abs_sub_comm]
      exact hj _ h
    · simp only [Stable.weight,sub_self,mul_zero,Real.exp_zero,one_mul]
      linarith only [hi,pow_nonneg hh.le 736,Real.exp_pos (-(1:ℝ)*(u-r.logRadius 0))]
  intro j hj t ht hu
  have h := hw.bound j hj ht hu
  simp only [Stable.weight,neg_one_mul,one_mul] at h
  linarith only [h]

end Quartic
end Character
end Critical.TwoLoop.Physical
