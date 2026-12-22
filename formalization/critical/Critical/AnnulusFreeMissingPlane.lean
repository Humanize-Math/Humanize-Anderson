import Critical.AnnulusFreePattern

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellMissingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellMissingVolume :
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


variable {F : (Directions l) →L[ℝ] K} {i j : Cell n}

omit [NeZero n] in
private theorem normalized_radius :
    (L₁)/8 = 256*(1+|M|)*Real.log N/8 * (t₀) := by
  ring

theorem missing_plane (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : decayVolume hκ * B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (i j : Cell n) (u : Directions l) :
    let T := F (beams l (tile x i) ((L₁)/16) u)
    |v.cellMean (M*Real.log N) x T j - v.raw x T j| ≤
      (g/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j))/2 * ‖u‖ := by
  intro T
  obtain ⟨hs,hr⟩ := h
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let V := fun d : ℝ => g*B*Real.exp (-κ*d)*‖u‖
  have hV (d : ℝ) : 0 ≤ V d := by unfold V; positivity
  rcases le_or_gt (dist (tile x i) (tile x j)) ((L₁)/8) with hd|hd
  · have hd' : FreeSum.separation x i j ≤ 256*(1+|M|)*Real.log N/8 := by
      unfold FreeSum.separation
      rw [div_le_iff₀ (by positivity),←normalized_radius]
      exact hd
    refine le_trans (b:=decayVolume hκ * V (M*Real.log N)) ?_
      (gradient_charge hκ hB hn hu hg (norm_nonneg u) (close_exponent hκ hm hq hn hd'))
    refine v.missing_bound T x j hκ (hV _) ?_
    intro p _ he
    have hu' := (beams l (tile x i) ((L₁)/16)).le_of_opNorm_le
      (beam_norm _ _ _) u
    rw [one_mul] at hu'
    refine (hs _ p).trans ?_
    have ht : M*Real.log N ≤ dist p.1 p.2/(t₀) :=
      (le_div_iff₀ (by positivity)).mpr he.le
    have he' : Real.exp (-(2*κ)*(dist p.1 p.2/(t₀))) ≤
        Real.exp (-κ*(M*Real.log N))*Real.exp (-κ*(dist p.1 p.2/(t₀))) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left ht hκ.le]
    refine (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ g*B))
      (by positivity : 0 ≤ (t₀)^6)) he' (by positivity) (by positivity)).trans_eq ?_
    unfold V
    ring
  have hd' : 256*(1+|M|)*Real.log N/8 ≤ FreeSum.separation x i j := by
    unfold FreeSum.separation
    rw [le_div_iff₀ (by positivity),←normalized_radius]
    exact hd.le
  refine le_trans (b:=decayVolume hκ * V (FreeSum.separation x i j)) ?_
    (gradient_charge hκ hB hn hu hg (norm_nonneg u) (far_exponent hκ hm hq hn hd'))
  exact v.missing_bound T x j hκ (hV _) (fun p h₁ _ => hr i j hd u p h₁)

end Critical.Tangent.FreeSum.View
