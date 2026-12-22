import Critical.TransitArcScalarCornerPrice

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

theorem shade_lift {d : ℝ} {w : ℂ} (hd : 0 ≤ d)
    (h : veil (s) 0 0 k * ‖w‖ ≤ s*d) : ‖w‖ ≤ d*weight (s) k := by
  have he : shade (s) 0 = 1 := by
    simp [shade,leg,frequency]
  rw [veil,he,one_mul,one_mul] at h
  apply le_of_mul_le_mul_left _ (shade_pos (s) k)
  rw [mul_left_comm]
  exact h.trans ((mul_comm (s) d).le.trans
    (mul_le_mul_of_nonneg_left (shade_weight (pos t).le k) hd))

def mainSpeed (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (t : ℝ) (k : I) := threeMeans μ V a t k + sixPairs μ V a t k

def SplitSpeed (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : ℝ → Channels Ω)
    (N σ r t : ℝ) (k : I) :=
  let z := mainSpeed μ a (V t) t k
  let f := fun u => triangle μ (V u) 0 0 k
  let g := fun u => variation μ (V u) 0 0 k
  DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧
  ‖deriv f t - z.1‖ ≤ cornerCost N r t 193 * weight (radiusTime t) k ∧
  ‖deriv g t - z.2‖ ≤ σ*cornerCost N r t 133 * weight (radiusTime t) k

theorem ThirdSpeed.split (hn : Wide N) (hs : 0 ≤ σ)
    (h : ThirdSpeed μ a U (Origin.root N) (1/Real.sqrt N) (duoScale N σ) r t 0 0 k) :
    SplitSpeed μ a U N σ r t k := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < Origin.root N := by linarith only [hn.2.1]
  obtain ⟨hl,hr⟩ := corner_prices hn hs r t
  obtain ⟨hf,hg,h₁,h₂⟩ := h
  rw [leading_zero,← mul_assoc,mul_right_comm (384*Stay.traceMass)] at h₁ h₂
  have hd (m : ℕ) : 0 ≤ cornerCost N r t m := by unfold cornerCost;positivity
  refine ⟨hf,hg,shade_lift k (hd _) ?_,shade_lift k (mul_nonneg hs (hd _)) ?_⟩
  · rw [mul_comm (s)]
    exact h₁.trans (mul_le_mul_of_nonneg_right hl (pos t).le)
  rw [mul_comm (s)]
  exact h₂.trans (mul_le_mul_of_nonneg_right hr (pos t).le)

end Critical.Tangent.Cubic.Feed.Scalar
