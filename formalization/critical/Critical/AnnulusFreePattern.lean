import Critical.AnnulusFreeZone
import Critical.AnnulusFreeDamping
import Critical.AnnulusFreeApertureSums

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellPatternFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellPatternVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} {v : View n N θ}


open Cylindrical.Channel
variable {l : ℕ} [NeZero n] {M κ B g : ℝ} {x : UnitTorus}
local notation "PT" => UnitTorus × UnitTorus
local notation "t₀" => 1/(n:ℝ)
local notation "L₁" => 256*(1+|M|)*Real.log N/(n:ℝ)

structure Pattern (v : View n N θ) (x : UnitTorus) (M g κ B : ℝ)
    (F : (Directions l) →L[ℝ] K) : Prop where
  spatial : ∀ u, ∀ p : PT,
    |(v.kernel (F u) p).re| ≤
      g*B*‖u‖/(1/(n:ℝ))^6 * Real.exp (-(2*κ)*(dist p.1 p.2/(1/(n:ℝ))))
  remote : ∀ i j : Cell n, (256*(1+|M|)*Real.log N/(n:ℝ))/8 < dist (tile x i) (tile x j) →
    ∀ u, ∀ p : PT, dist p.1 (tile x j) < (1/(n:ℝ))/2 →
    |(v.kernel (F (beams l (tile x i) ((256*(1+|M|)*Real.log N/(n:ℝ))/16) u)) p).re| ≤
      g*B*Real.exp (-κ*FreeSum.separation x i j)*‖u‖/(1/(n:ℝ))^6 * Real.exp (-κ*(dist p.1 p.2/(1/(n:ℝ))))

variable {F : (Directions l) →L[ℝ] K} {i j : Cell n}

theorem cell_stripe (v : View n N θ) (T : K) (x : UnitTorus) (i : Cell n) (ℓ : ℝ)
    (hκ : 0 < κ) (hb : 0 ≤ B)
    (hf : ∀ p : PT, dist p.1 (tile x i) < (t₀)/2 →
      |(v.kernel T p).re| ≤ B/(t₀)^6 * Real.exp (-κ*(dist p.1 p.2/(t₀)))) :
    |v.cellMean ℓ x T i| ≤ decayVolume hκ * B := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu : (t₀) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast NeZero.pos n)
  have he : v.cellMean ℓ x T i =
      ((t₀)^2)⁻¹ * tiles (t₀) ℓ (fun p => (v.kernel T p).re) (tile x i) := by
    rw [moved_cell, View.cellMean, ←integral_const_mul]
    rfl
  rw [he]
  exact stripe_bound hκ (by positivity) hu hb (a:=tile x i) (patch_meas _ _ _)
    (fun p hp => ⟨hp.1,Set.mem_univ _⟩) (fun p hp => hf p hp.1)

theorem Pattern.cut (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hg : 0 < g) (i : Cell n) (u : Directions l) :
    |v.cellMean (M*Real.log N) x (F u) i| ≤ decayVolume hκ * (g*B*‖u‖) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨hs,_⟩ := h
  refine v.cell_stripe (F u) x i (M*Real.log N) hκ (by positivity) ?_
  intro p _
  refine (hs u p).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith only [show 0 ≤ κ*(dist p.1 p.2/(t₀)) by positivity]

theorem far_plane (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : decayVolume hκ * B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (hd : (L₁)/8 < dist (tile x i) (tile x j)) (u : Directions l) :
    |v.raw x (F (beams l (tile x i) ((L₁)/16) u)) j| ≤
      (g/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j))/2 * ‖u‖ := by
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hd' : 256*(1+|M|)*Real.log N/8 ≤ FreeSum.separation x i j := by
    unfold FreeSum.separation
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : _ = (L₁)/8)) hd.le
  obtain ⟨_,hr⟩ := h
  exact (v.raw_stripe_bound (F (beams l (tile x i) ((L₁)/16) u)) x j hκ (show 0 ≤ g*B*Real.exp (-κ*FreeSum.separation x i j)*‖u‖
    by positivity) (hr i j hd u)).trans
    (gradient_charge hκ hB hn hu hg (norm_nonneg u) (far_exponent hκ hm hq hn hd'))

end Critical.Tangent.FreeSum.View
