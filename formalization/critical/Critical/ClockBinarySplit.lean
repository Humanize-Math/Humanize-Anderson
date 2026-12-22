import Critical.ClockBinaryCurve

/-! The mixed channel shares the same retained mean and its dynamic angular profile. -/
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


def triangles (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  three μ (r.field j t) v.p.a t k/r.profile j t - triangle r j t 0 0 -
    B r j G t*κ*(4*cutoff (arg G (radiusTime t) k)+4*cutoff (arg G (radiusTime t) k/2)-8)

def motion (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  pairCorrection G (kineticSpeed r j t) (radiusTime t) (flux r j t/Real.sqrt G.det) 2 k

def transport (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  Pin.drift r j t 0 k * (ratio r j t k - 1)

def readAt (G : KineticMatrix) (t : ℝ) (k : Grid 4) (x : ℝ) :=
  Stable.seminorm G k t x / (1+axisValue G k)

variable (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
  (hs : Stationary μ (r.field j t) t) (h : Valid r j)
  (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) (hp : 0 < r.profile j t)

include hi hs

theorem actual (k : Grid 4) :
    ratio r j t k = mixedPair μ (r.field j t) k / r.profile j t := by
  rw [ratio,value hi hs]

include hp

include h ht in
theorem split (G : KineticMatrix) (k : Grid 4) :
    cost r G k j t = readAt G t k (triangles r G j t k) +
      pointPair G t k (meanError r G j t) + readAt G t k (transport r j t k) -
      readAt G t k (motion r G j t k) := by
  have he : rate r j t k =
      three μ (r.field j t) v.p.a t k/r.profile j t + Pin.drift r j t 0 k*ratio r j t k := by
    rw [rate,velocity hi hs,loop_rate hi hs h ht hp,actual hi hs]
    have hu (k) : Projection.mode μ (r.field j t) k = M r j k t := rfl
    simp only [Pin.drift,edgeRate,hu]
    ring
  have h₀ (D : KineticMatrix) : arg D (radiusTime t) 0 = 0 := by
    simp [arg,matrixForm,periodicFrequency,gridPoint]
  have hw : source r j G t k = triangles r G j t k + meanError r G j t 0 k +
      transport r j t k - motion r G j t k := by
    simp only [source,he,triangles,meanError,edgeError,meanShape,transport,motion,tiltSpeed,
      pairCorrection,h₀,neg_zero,Real.exp_zero,Pin.drift,loopRate]
    ring
  rw [cost,hw]
  change readAt G t k _ = _ + readAt G t k (meanError r G j t 0 k) + _ - _
  unfold readAt Stable.seminorm
  ring

variable (hr : Mean.Preserves (r.field j t)) (hG : matrixCube G (1/8))
include hr hG

theorem normalized (k : Grid 4) :
    Stable.damp G k t * |ratio r j t k - 1| ≤
      Mean.pairCost μ (r.field j t) t / r.profile j t ∧
    Stable.damp G k t/(1+axisValue G k) * |ratio r j t k - 1| ≤
      (allowance*radiusTime t)*(Mean.pairCost μ (r.field j t) t / r.profile j t) := by
  have hh : |ratio r j t k - 1| = |difference μ (r.field j t) k| / r.profile j t := by
    rw [actual hi hs,div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
    rfl
  rw [hh,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (scalar hi hs hG k) hp.le,
    div_le_div_of_nonneg_right (point hi hs hr hG k) hp.le⟩


open Pin

theorem transport_bound {T : ℝ} (hedge : ∀ k, |edgeRate r j t k| ≤ T) (hloop : |loopRate r j t| ≤ T)
    (k : Grid 4) :
    |readAt G t k (transport r j t k)| ≤
      7*T*allowance*(Mean.pairCost μ (r.field j t) t / r.profile j t) := by
  let R := Mean.pairCost μ (r.field j t) t / r.profile j t
  let s := Stable.damp G k t
  let τ := radiusTime t
  have hc : 0 ≤ T := (abs_nonneg _).trans hloop
  have ha : 1 ≤ allowance := by linarith only [allowance_lo]
  have hτ : 0 < τ := Mass.pos _
  have hs' : 0 < s := Real.exp_pos _
  have he' : 0 ≤ axisValue G k := form_nonneg hG _
  obtain ⟨hn,hb⟩ := normalized hi hs hp hr hG k
  have hr : 0 ≤ R := (mul_nonneg hs'.le (abs_nonneg _)).trans hn
  have hh := mul_le_mul (drift_bound hedge hloop 0 k) hb
      (mul_nonneg (div_nonneg hs'.le (by positivity)) (abs_nonneg _)) (by positivity)
  change |s*(drift r j t 0 k*(ratio r j t k-1))/τ/(1+axisValue G k)| ≤ 7*T*allowance*R
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hs',abs_of_pos hτ,abs_of_pos (by positivity : 0 < 1+axisValue G k)]
  rw [show s*(|drift r j t 0 k| * |ratio r j t k-1|)/τ/(1+axisValue G k) =
        |drift r j t 0 k| *(s/(1+axisValue G k)* |ratio r j t k-1|)/τ by ring,
      div_le_iff₀ hτ]
  exact hh.trans (by change 5*T*(allowance*τ*R) ≤ _
                     linarith only [show 0 ≤ T*τ*allowance*R by positivity])

end Diagonal
end Character
end Critical.TwoLoop.Physical
