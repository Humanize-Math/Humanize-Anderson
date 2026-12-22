import Critical.ClockModeControl
import Critical.ClockModeRaw

/-! The third-cumulant remainder equation, including the derivative of both running coefficients. -/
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

open Quadrature

def cubicProfile (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  scaled (Quadrature.raw G (shift r j t) (B r j G t) k) (radiusTime t)

def cubicGenerator (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  2*Quadrature.raw G (shift r j t) (B r j G t) k (radiusTime t) +
  flux r j t / Real.sqrt G.det * scaled (mainRaw G k) (radiusTime t) +
  axisValue (kineticSpeed r j t) k * scaled (kineticRaw G k) (radiusTime t)

namespace Valid
variable [IsProbabilityMeasure μ] (h : Valid r j)
include h
local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))
local notation "I'" => Ioo (r.logRadius j) (r.logRadius (j+1))

theorem cubic_derivative (G : KineticMatrix) (k : Grid 4) (ht : t ∈ I') :
    HasDerivAt (fun u => cubicProfile r j G u k)
      (cubicGenerator r j G t k-2*cubicProfile r j G t k) t := by
  obtain ⟨hx,hy,hz⟩ := raw_cont G k
  have he := ((scaled_deriv hx t).add
    (((h.flux_deriv ht).div_const (Real.sqrt G.det)).mul (scaled_deriv hy t))).add
      ((h.kinetic_derivative k ht).mul (scaled_deriv hz t))
  simp only [cubicProfile,scaled_raw]
  convert he using 1
  unfold cubicGenerator Quadrature.raw B
  ring

theorem cubic_cont (G : KineticMatrix) (k : Grid 4) :
    ContinuousOn (fun u => cubicProfile r j G u k) I := by
  obtain ⟨hx,hy,hz⟩ := raw_cont G k
  have hc {f : ℝ → ℝ} (hf : Continuous f) :
      ContinuousOn (fun s => scaled f (radiusTime s)) I :=
    (continuous_iff_continuousAt.mpr fun s => (scaled_deriv hf s).continuousAt).continuousOn
  simp only [cubicProfile,scaled_raw]
  exact ((hc hx).add ((h.scalar_cont G).mul (hc hy))).add ((h.kinetic_cont k).mul (hc hz))

end Valid

namespace Stable

def thirdValue (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  gauss G (radiusTime t) (1/2) k * (thirdRatio r j t k - cubicProfile r j G t k)

def thirdCost (r : v.Retained) (G : KineticMatrix) (k : Grid 4) (j : ℕ) (t : ℝ) :=
  gauss G (radiusTime t) (1/2) k * (slopeThird r j t k - cubicGenerator r j G t k)

theorem split_gauss (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    gauss G t 1 k = gauss G t (1/2) k * gauss G t (1/2) k := by
  unfold gauss
  rw [← Real.exp_add]
  congr 1
  ring

theorem gauss_half_deriv (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    HasDerivAt (fun s => gauss G (radiusTime s) (1/2) k)
      (-arg G (radiusTime t) k * gauss G (radiusTime t) (1/2) k) t := by
  convert (((Mass.radius_deriv t).mul_const (axisValue G k)).const_mul (-(1/2))).exp using 1
  unfold gauss arg axisValue
  ring

theorem third_derivative [IsProbabilityMeasure μ] (h : Valid r j) (G : KineticMatrix)
    (k : Grid 4) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)))
    (hp : 0 < r.profile j t) :
    HasDerivAt (thirdValue r G k j)
      (-(2+arg G (radiusTime t) k)*thirdValue r G k j t + thirdCost r G k j t) t := by
  convert (gauss_half_deriv G t k).mul
    ((h.ratio_deriv k ht hp).sub (h.cubic_derivative G k ht)) using 1
  unfold thirdValue thirdCost
  ring

variable {F V : ℕ → ℝ → ℝ} {M η c ε : ℝ}

theorem Through.third [IsProbabilityMeasure μ]
    (h : Through r G M η ω ε) (k : Grid 4)
    (hf : Control r (thirdValue r G k) (thirdCost r G k) M η ω l u ε) :
    Run (thirdValue r G k) r.logRadius r.k M η ω l u ε := by
  refine ⟨h.positive,h.constant,h.rate,h.slow,r.ordered,?_,h.nonneg,h.amount,hf.switch,hf.start⟩
  intro j hj d h₀ hu
  have hv := h.regular j hj
  have hc : Continuous (fun t => gauss G (radiusTime t) (1/2) k) :=
    continuous_iff_continuousAt.mpr fun t => (gauss_half_deriv G t k).continuousAt
  have he := hc.continuousOn.mul
    ((hv.ratio_cont k (h.variance j hj)).sub (hv.cubic_cont G k))
  refine ⟨he.mono (Icc_subset_Icc le_rfl h₀.2),?_⟩
  intro t ht
  have hx : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)) := ⟨ht.1,ht.2.trans_le h₀.2⟩
  exact ⟨_,_,third_derivative hv G k hx (h.variance j hj t (Ioo_subset_Icc_self hx)),
    by linarith only [arg_nonneg h.cube (Mass.pos t) k],hf.flow j hj t hx (ht.2.trans_le hu)⟩

def ThirdInput (r : v.Retained) (G : KineticMatrix) (C η ω l u ε : ℝ) : Prop :=
  ∀ k, Control r (thirdValue r G k) (thirdCost r G k) (C/40) η ω l u ε

theorem ThirdInput.bounds [IsProbabilityMeasure μ]
    (h : Through r G (C/40) η ω ε) (hf : ThirdInput r G C η ω l u ε)
    (hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hu : t ≤ u)
    (hb : η ≤ (B r j G t)^(5/4:ℝ)) :
    Backward.ThirdBound r j G t (C/40*Profile.price (B r j G t) ω l u t) := by
  intro k
  have hh := (h.third k (hf k)).bound j hj ht hu
  have he : weight η ω l u t ≤ Profile.price (B r j G t) ω l u t :=
    add_le_add (add_le_add hb le_rfl) le_rfl
  have ha := hh.trans (mul_le_mul_of_nonneg_left he h.constant)
  have hc : 0 < gauss G (radiusTime t) (1/2) k := Real.exp_pos _
  rw [(cubic_blend _ _ _ _ _).eq,← mul_sub,abs_mul,abs_of_pos (show 0 < gauss G (radiusTime t) 1 k from Real.exp_pos _)]
  rw [thirdValue,abs_mul,abs_of_pos hc] at ha
  rw [split_gauss,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha hc.le).trans_eq (mul_comm _ _)

end Stable
end Critical.TwoLoop.Physical

