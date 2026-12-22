import Critical.TransitArcScalarMainSpeed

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
variable [IsProbabilityMeasure μ]
variable {tick fee cost : ℕ → ℝ} {a₀ m : ℕ}

def ThirdChanges (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (a₀ m : ℕ) (fee cost : ℕ → ℝ) (k : I) :=
  ∀ n ∈ Finset.Ico a₀ m, let z := tick (n+1)
    ‖triangle μ (Y (n+1) z) 0 0 k - triangle μ (Y n z) 0 0 k‖ ≤ fee n * weight (radiusTime z) k ∧
    ‖variation μ (Y (n+1) z) 0 0 k - variation μ (Y n z) 0 0 k‖ ≤ cost n * weight (radiusTime z) k

theorem third_changes
    (hf : ∀ i, 0 ≤ fee i) (hg : ∀ i, 0 ≤ cost i)
    (h₁ : Jumps ![(0:I),0,k] ![0,k,0] tick
      (Ordered.basic μ Y ![0,0,k] ![0,k,0]) a₀ m fee)
    (h₂ : Jumps ![(0:I),0,k] ![0,k,0] tick
      (Ordered.marked μ Y ![0,0,k] ![0,k,0]) a₀ m cost) :
    ThirdChanges μ Y tick a₀ m fee cost k := by
  intro n hn
  have hh := h₁ n hn
  have ht := h₂ n hn
  have hw (z : ℝ) : width (radiusTime z) 3 = radiusTime z := by
    have hu := pos z
    unfold width
    field_simp
    ring
  simp only [tube_three,Fintype.card_fin,hw,Ordered.basic,Ordered.marked,raw_three,linear_three]
    at hh ht
  exact ⟨shade_lift k (hf n) hh,shade_lift k (hg n) ht⟩

theorem ordinary_initial (hn : Wide N)
    (h : Ordered.crude μ V (radiusTime t) (Origin.root N) (1/Real.sqrt N) T) :
    Price (radiusTime t) (1/Origin.root N^149) (triangle μ V 0 0) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < Origin.root N := by linarith only [hn.2.1]
  have hw : width (radiusTime t) 3 = radiusTime t := by
    have hu := pos t
    unfold width
    field_simp
    ring
  have he : Origin.root N * (1/Real.sqrt N)^3 = 1/Origin.root N^149 := by
    rw [show Real.sqrt N = Origin.root N^50 by
      unfold Origin.root
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
      norm_num]
    field_simp
    ring
  refine ⟨pos _,by positivity,?_⟩
  intro k
  have hc := (h.read (by decide : 1 ≤ Fintype.card (Fin 3)) (by decide)
    ![(0:I),0,k] ![0,k,0]).1
  simp only [tube_three,Fintype.card_fin,hw,raw_three,he] at hc
  exact shade_lift k (by positivity) hc

end Critical.Tangent.Cubic.Feed.Scalar
