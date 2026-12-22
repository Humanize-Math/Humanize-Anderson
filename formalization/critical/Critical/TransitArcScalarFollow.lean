import Critical.TransitArcScalarTrack
import Critical.TransitArcScalarTiny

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


local notation "H₀" => Origin.root N
variable {f : ℝ}

theorem third_fees (hn : Wide N) (hs : 0 < σ) (hf : Ordered.Tiny f N)
    (hc : ((Finset.Ico i₀ m).card:ℝ) ≤ N^2/8) (hu : n ≤ 122) :
    ∑ _j ∈ Finset.Ico i₀ m, ((Real.exp (-f*N/64)+256/N^9)*σ) ≤
      (σ/(H₀)^n)*(1/N) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H₀ := by linarith only [hn.2.1]
  have hk := zero_lt_one.trans_le hh
  have hN : 256 ≤ N := by
    have hu := (le_self_pow₀ hh (by decide : (100:ℕ) ≠ 0)).trans_eq (hundred hp)
    linarith only [hn.2.1,hu]
  have he : N^2*Real.exp (-f*N/64) ≤ 1/N^3 := by
    unfold Ordered.Tiny at hf
    rw [div_pow,one_pow,show Real.sqrt N^6 = N^3 by
      rw [show (6:ℕ)=2*3 by decide,pow_mul,Real.sq_sqrt hp.le]] at hf
    exact hf
  have hv : N^2*(256/N^9) ≤ 1/N^3 := by
    have hm : 256 ≤ N^4 := hN.trans (le_self_pow₀ hn.1 (by decide))
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm
      (by positivity)) (sq_nonneg N)).trans_eq ?_
    field_simp;ring
  have hd : (H₀)^n ≤ N^2 := by
    rw [show N^2 = (H₀)^200 by rw [show (200:ℕ) = 100*2 by decide,pow_mul,hundred hp]]
    exact pow_le_pow_right₀ hh (by omega)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  refine le_trans (b:=(N^2*Real.exp (-f*N/64)+N^2*(256/N^9))*(σ/8))
    (le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add he hv) (by positivity : 0 ≤ σ/8)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hs.le (by positivity) hd) (by positivity))
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ σ*N^3 by positivity]

variable {F : ℕ → ℝ → ℂ}

theorem follow (hn : Wide N) (hs : 0 < σ) (hf : Ordered.Tiny f N)
    (hc : ((Finset.Ico i₀ m).card:ℝ) ≤ N^2/8) (hu : n ≤ 122)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i₀) (tick (i₀+1)))
    (hd : Each tick i₀ m r y (fun j t => DifferentiableAt ℝ (F j) t))
    (hv : Each tick i₀ m r y (fun j t => ‖deriv (F j) t‖ ≤
      σ*(cornerCost N r t n*weight (radiusTime t) k) + ‖F j t‖/4))
    (h₀ : ‖F i₀ r‖ ≤ σ/(H₀)^n*weight (radiusTime r) k)
    (hj : WeightChanges F tick i₀ m (fun _ => (Real.exp (-f*N/64)+256/N^9)*σ) k) :
    Each tick i₀ m r y (fun j t => ‖F j t‖ ≤ σ*(4*cornerCost N r t n*weight (radiusTime t) k)) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H₀ := by linarith only [hn.2.1]
  have he := third_fees hn hs hf hc hu
  have ha (t : ℝ) :
      σ*(cornerCost N r t n*weight (radiusTime t) k) =
        (σ/(H₀)^n*(1/N)+σ/(H₀)^n*Real.exp (r-t))*weight (radiusTime t) k := by
    unfold cornerCost;ring
  have hl := track k (by positivity : 0 < σ/(H₀)^n*(1/N))
    (by positivity : 0 ≤ σ/(H₀)^n) hm hi hd (by
      intro j hj t ht ht'
      rw [← ha]
      exact hv j hj t ht ht') h₀ hj he
  intro j hj t ht ht'
  refine (hl j hj t ht ht').trans_eq ?_
  unfold cap grow cornerCost
  ring

end Critical.Tangent.Cubic.Feed.Scalar
