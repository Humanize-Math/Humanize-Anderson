import Critical.ClockBinaryVelocity

/-! The measured mixed ratio and the heat profile satisfy differential equations on a physical arc. -/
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


namespace Diagonal

def ratio (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  (∫ z, realSlot μ (r.field j t) k z*realSlot μ (r.field j t) 0 z ∂μ) / r.profile j t

def rate (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  (∫ z, realSlot μ (r.velocity j t) k z * realSlot μ (r.field j t) 0 z +
    realSlot μ (r.field j t) k z * realSlot μ (r.velocity j t) 0 z ∂μ) / r.profile j t -
      flux r j t / r.profile j t * ratio r j t k

def defect (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  ratio r j t k - (1+pairCorrection G (shift r j t) (radiusTime t) (B r j G t) 2 k)

def source (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  let τ := radiusTime t
  let g := arg G τ k
  let p := 2*(1-cutoff g)+2*halfJ g
  let s := 4*(cutoff g-Real.exp (-g))+4*(cutoff (g/2)-1)
  rate r j t k - (flux r j t / Real.sqrt G.det*κ*p + B r j G t*κ*s -
    2*tiltSpeed G (shift r j t) (kineticSpeed r j t) τ k)

def along (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  Stable.seminorm G k t (defect r j G t k)/(1+axisValue G k)

def cost (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  Stable.seminorm G k t (source r j G t k)/(1+axisValue G k)

variable (h : Valid r j)
include h
local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))
local notation "I'" => Ioo (r.logRadius j) (r.logRadius (j+1))

theorem defect_cont (G : KineticMatrix) (k : Grid 4) (hp : ∀ t ∈ I, 0 < r.profile j t) :
    ContinuousOn (fun u => defect r j G u k) I := by
  have h₀ : ContinuousOn radiusTime I := by unfold radiusTime; fun_prop
  have he : Continuous (fun t => cutoff (arg G (radiusTime t) k)) :=
    continuous_iff_continuousAt.mpr fun t => (cutoff_deriv (axisValue G k) t).continuousAt
  have hh : Continuous (fun t => halfJ (arg G (radiusTime t) k)) :=
    continuous_iff_continuousAt.mpr fun t => (halfJ_deriv (axisValue G k) t).continuousAt
  have hd : ContinuousOn (fun u => ratio r j u k) I :=
    (((h.centeredCurve k k Complex.reCLM).mul
      (h.centeredCurve 0 0 Complex.reCLM)).value.some.mean_cont (μ := μ)).div
        ((h.diagonalCurve 0).value.some.variance_cont (μ := μ)) (fun s hs => (hp s hs).ne')
  exact hd.sub (continuousOn_const.add ((((h.scalar_cont G).mul continuousOn_const).mul
    ((continuousOn_const.mul (continuousOn_const.sub he.continuousOn)).add
      (continuousOn_const.mul hh.continuousOn))).sub
      ((continuousOn_const.mul (h₀.mul (h.kinetic_cont k))).mul he.continuousOn)))

theorem derivative (G : KineticMatrix) (k : Grid 4) (ht : t ∈ I') (hp : 0 < r.profile j t) :
    HasDerivAt (fun u => defect r j G u k) (source r j G t k) t := by
  have hr : HasDerivAt (fun u => ratio r j u k) (rate r j t k) t := by
    have hc := ((h.centeredCurve k k Complex.reCLM).mul
      (h.centeredCurve 0 0 Complex.reCLM)).derivative μ ht
    convert hc.div (h.flux_deriv ht) hp.ne' using 1
    change rate r j t k = ((∫ z, realSlot μ (r.velocity j t) k z * realSlot μ (r.field j t) 0 z +
        realSlot μ (r.field j t) k z * realSlot μ (r.velocity j t) 0 z ∂μ) * r.profile j t -
      (∫ z, realSlot μ (r.field j t) k z*realSlot μ (r.field j t) 0 z ∂μ) * flux r j t) / _
    unfold rate ratio
    field_simp
    ring
  have he := ((cutoff_deriv (axisValue G k) t).const_sub 1).const_mul 2
  have hj := (halfJ_deriv (axisValue G k) t).const_mul 2
  have hu := (((h.flux_deriv ht).div_const (Real.sqrt G.det)).mul_const κ).mul (he.add hj)
  convert hr.sub ((hu.sub ((h.tilt_derivative G k ht).const_mul 2)).const_add 1) using 1
  · funext u
    unfold defect pairCorrection B arg axisValue
    ring
  unfold source arg axisValue B
  ring

omit h in
theorem run {M η ε : ℝ} (k : Grid 4)
    (hg : Stable.Through r G M η ω ε)
    (hf : Stable.Control r (along r G k) (cost r G k) M η ω l u ε) :
    Stable.Run (along r G k) r.logRadius r.k M η ω l u ε := by
  apply hg.solve k hf
  · intro j hj
    exact (Stable.seminorm_cont (defect_cont (hg.regular j hj) G k (hg.variance j hj)) G k).div_const _
  intro j hj t ht
  have hh := derivative (hg.regular j hj) G k ht (hg.variance j hj t (Ioo_subset_Icc_self ht))
  convert (Stable.seminorm_deriv hh G k).div_const (1+axisValue G k) using 1
  unfold along cost
  ring

end Diagonal
end Character
end Critical.TwoLoop.Physical
