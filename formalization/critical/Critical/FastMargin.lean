import Critical.FastSample
import Critical.GapRandom

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

open Screen Modes
local instance fastMarginFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {d : Sample Ω}
  {a x : Coordinates.Kinetic} {s t β δ : ℝ} {G : KineticMatrix}

/-- The fixed physical gap may be tested with a moving reference,
including its own anisotropic spectrum. -/
private theorem distorted {a f : RealAxis.HeatSymbol} {δ : ℝ}
    (h : ∀ k, (1-δ/64)*f.ω k ≤ a.ω k) (hd : 0 < δ) (hle : δ ≤ 1) (ht : 0 < t)
    (u : UnitTorusL2) :
    (⟪corr a t u,u⟫_ℂ).re ≤
      (⟪corr f t u,u⟫_ℂ).re + δ/2/t*‖u‖^2 := by
  let b := 1-δ/64
  have hb : 1/2 ≤ b := by unfold b; linarith only [hle]
  have hb' : b ≤ 1 := by unfold b; linarith only [hd]
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hs : 0 < t*b := mul_pos ht hp
  have hst : t*b ≤ t := mul_le_of_le_one_right ht.le hb'
  have hu : (⟪corr a t u,u⟫_ℂ).re ≤ (⟪corr f (t*b) u,u⟫_ℂ).re := by
    refine hasSum_le (fun k => ?_) (corr_sum a ht u) (corr_sum f hs u)
    exact mul_le_mul_of_nonneg_right
      (corr_rescale ht (f.pos k) hp hb' (h k)) (sq_nonneg _)
  have hc : 4/(t*b)^2*(t-t*b) ≤ δ/2/t := by
    have hhalf : t/2 ≤ t*b := by linarith only [mul_le_mul_of_nonneg_left hb ht.le]
    calc
      _ ≤ 4/(t/2)^2*(t-t*b) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hhalf 2)) (sub_nonneg.mpr hst)
      _ = δ/4/t := by unfold b; field_simp; ring
      _ ≤ δ/2/t := div_le_div_of_nonneg_right (by linarith only [hd]) ht.le
  linarith only [hu,corr_drop f hs hst u,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)]

theorem line_near (ha : ‖a‖ ≤ β/1024) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖line a s‖ ≤ β/1024 := by
  rw [line,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)).trans ha

private theorem comparison (hβ : 0 < β) (hG : matrixCube G (β/1024))
    (hx : ‖x‖ ≤ β/1024) (hu : ‖x‖ ≤ 1/8) (k : Grid 4) :
    (1-β/64)*refSymbol x k ≤ matrixSymbol G k := by
  have hh : refSymbol x k - massiveFrequency 1 k ≤ 4*(β/1024)*frequency k :=
    (abs_le.mp ((Trajectory.Body.cube (0,0,x) hx).bound (by positivity) k)).2
  have he : massiveFrequency 1 k = 1+frequency k := rfl
  have h := mul_le_mul_of_nonneg_left (refSymbol_low hu k) hβ.le
  rw [he] at h
  linarith only [h,hβ,hh,(abs_le.mp (hG.bound (by positivity) k)).1]

theorem safe_of_lower (ht : 0 < t) (hβ : 0 < β) (hb : β ≤ 1) (hd : β ≤ δ)
    (hG : matrixCube G (1/8)) (hn : matrixCube G (β/1024)) (ha : ‖a‖ ≤ β/1024)
    (hg : ∀ z, Lower (matrixHeat G hG) (form (d.A z)) t δ) :
    Safe d t a (t/(β/2)) := by
  intro s hs
  have hx := line_near ha hs
  have hu : ‖line a s‖ ≤ 1/8 := hx.trans (by linarith only [hb])
  refine ⟨ht,hu,by positivity,?_⟩
  intro z u
  have h := distorted (a := matrixHeat G hG)
    (f := matrixHeat _ (Trajectory.Body.cube (0,0,line a s) hu))
    (comparison hβ hn hx hu) hβ hb ht (u:E₀)
  have he := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd ht.le)
    (sq_nonneg ‖(u:E₀)‖)).trans (hg z u)
  change β/t*‖(u:E₀)‖^2 ≤ (⟪d.A z u,(u:E₀)⟫_ℂ).re +
    (⟪corr (matrixHeat G hG) t (u:E₀),(u:E₀)⟫_ℂ).re at he
  rw [screen_eq ht hu]
  change ‖(u:E₀)‖^2 ≤ _*(⟪d.A z u + (corr _ t) (u:E₀),(u:E₀)⟫_ℂ).re
  rw [inner_add_left,Complex.add_re,← inv_div,inv_mul_eq_div,le_div_iff₀
    (by positivity : 0 < β/2/t),mul_comm]
  rw [show β/t = 2*(β/2/t) by ring] at he
  linarith only [h,he]

end Critical.LinearFlow.Meter

