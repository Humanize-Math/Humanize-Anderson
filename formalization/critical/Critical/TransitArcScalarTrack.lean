import Critical.TransitArcScalarThirdChanges

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)



variable (a : RealAxis.HeatSymbol) (t : ℝ)

variable {μ V a t}


open Shield.Alarm.Mass (radiusTime pos)
open Warm (veil shade shade_pos shade_weight veil_pos)
variable {D : ℝ} {x : Column}
local notation "s" => radiusTime t


open Ordered (fourthLimit Fourth fourth_ring)
variable {Y : ℕ → ℝ → Channels Ω} {H g T r : ℝ} {n : ℕ}


open Origin
variable {N σ : ℝ}


open Warm (leg)
variable {U : ℝ → Channels Ω}


open Ordered (Jumps tube_three raw_three linear_three width)

variable {A D : ℝ} {tick fee : ℕ → ℝ} {i₀ m : ℕ} {y : ℝ}
open Ordered (grow grow_pos)
open Set

def cap (A D r : ℝ) (k : I) (t : ℝ) :=
  grow A D r t * weight (radiusTime t) k

theorem cap_scaled (A D r t : ℝ) (k : I) :
    cap A D r k t / Real.exp t = 4*(A*Real.exp t+D*Real.exp r) *
      (1+radiusTime t*frequency k)*Real.exp (radiusTime t/16*frequency k) := by
  unfold cap grow weight warmWeight
  rw [Real.exp_sub]
  unfold radiusTime
  field_simp
  ring

theorem cap_rising (ha : 0 < A) (hd : 0 ≤ D) (r : ℝ) :
    Feed.Rising (cap A D r k) := by
  refine ⟨fun u => mul_pos (grow_pos ha hd _ _) (weight_pos (pos _) _),?_⟩
  intro t y ht
  dsimp only
  rw [cap_scaled,cap_scaled]
  have hu : radiusTime t ≤ radiusTime y :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht) _
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hp := pos t
  have hq := pos y
  gcongr

def WeightChanges (Y : ℕ → ℝ → ℂ) (tick : ℕ → ℝ) (i m : ℕ) (fee : ℕ → ℝ) (k : I) :=
  ∀ j ∈ Finset.Ico i m, let t := tick (j+1)
    ‖Y (j+1) t - Y j t‖ ≤ fee j * weight (radiusTime t) k

variable {F : ℕ → ℝ → ℂ}

theorem WeightChanges.relative (h : WeightChanges F tick i₀ m fee k)
    (hj : ∑ j ∈ Finset.Ico i₀ m, fee j ≤ A) (ha : 0 < A) (hd : 0 ≤ D) (r : ℝ) :
    relativeJumps tick F i₀ m (cap A D r k) ≤ 1/4 := by
  refine le_trans (b:=(∑ j ∈ Finset.Ico i₀ m, fee j)/(4*A)) ?_ ?_
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hu => ?_
    let u := tick (j+1)
    have hw := weight_pos (pos u) k
    have hg : 4*A ≤ grow A D r u :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
    have hf : 0 ≤ fee j := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h j hu)) hw
    change ‖F (j+1) u - F j u‖ / (grow A D r u * weight (radiusTime u) k) ≤ fee j / (4*A)
    rw [div_le_div_iff₀ (mul_pos (grow_pos ha hd r u) hw) (by positivity)]
    exact (mul_le_mul (h j hu) hg (by positivity) (mul_nonneg hf hw.le)).trans_eq (by ring)
  rw [div_le_div_iff₀ (by positivity : 0 < 4*A) (by norm_num : (0:ℝ) < 4)]
  linarith only [hj]

theorem track (ha : 0 < A) (hd : 0 ≤ D)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i₀) (tick (i₀+1)))
    (hf : Each tick i₀ m r y (fun j t => DifferentiableAt ℝ (F j) t))
    (hv : Each tick i₀ m r y (fun j t => ‖deriv (F j) t‖ ≤
      (A+D*Real.exp (r-t))*weight (radiusTime t) k + ‖F j t‖/4))
    (h₀ : ‖F i₀ r‖ ≤ D*weight (radiusTime r) k)
    (hj : WeightChanges F tick i₀ m fee k) (hc : ∑ j ∈ Finset.Ico i₀ m, fee j ≤ A) :
    Each tick i₀ m r y (fun j t => ‖F j t‖ ≤ cap A D r k t) := by
  have he (t : ℝ) : cap A D r k t / 4 = (A+D*Real.exp (r-t))*weight (radiusTime t) k := by
    unfold cap grow;ring
  have he₀ : ‖F i₀ r‖ ≤ cap A D r k r / 4 := by
    rw [he,sub_self,Real.exp_zero,mul_one]
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (weight_pos (pos _) _).le)
  refine (cap_rising k ha hd r).control hm hi
    (fun j h₁ t h₂ h₃ => (hf j h₁ t h₂ h₃).hasDerivAt)
    ?_ he₀ (hj.relative k hc ha hd r)
  intro j h₁ t h₂ h₃
  rw [he]
  exact hv j h₁ t h₂ h₃

end Critical.Tangent.Cubic.Feed.Scalar
