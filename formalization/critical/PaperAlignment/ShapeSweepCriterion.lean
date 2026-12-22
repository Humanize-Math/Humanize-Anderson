import PaperAlignment.ShapeSweepPortion

/-! No shape-dependent speed or subinterval length enters the criterion.
The source is probed only in a fixed, weakly open neighborhood of its limit. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepCriterionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1

variable {ν : Law} {J R H δ u t : ℝ} {i : ℕ → Cutoff}
variable [StandardBorelSpace Ω] [Nonempty Ω]
open ShapeGauges Tangent.Match TwoLoop.Return.FinitePart

def holds (F : ShapeGauges W φ ψ m D L) (C H J R : ℝ)
    (hu : β ≤ 1/100000000) (ν : Law) (δ : ℝ) : Prop :=
  ∀ (z : Place) (h : z ∈ domain L), matrixCube z.2.G (1/Real.sqrt L) →
    |z.2.clock/L - 1| ≤ 2*β/1000 →
    Paper.BL.ld ν (stateLaw W (segment φ ψ z.1 h.1) L z.2) ≤ δ →
      certified F C H J R hu z

theorem box_scales (hi : Tendsto i atTop (Cutoff.approach u))
    (hβ : 0 < β) (B : ℝ) :
    ∀ᶠ n in atTop, (B+1)/(i n).length ≤ 1/32 ∧
      (B+1)/(i n).length ≤ 1/Real.sqrt (i n).length ∧
      ∀ y, |y-(i n).y| ≤ B+1 → |y/(i n).length - 1| ≤ 2*β/1000 := by
  have hn := Cutoff.length_tendsto.comp hi
  have ht := (tendsto_const_nhds (x := B+1)).div_atTop hn
  have hy : Tendsto (fun n => |(i n).y/(i n).length - 1|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using ((ratio_limit hi).sub_const 1).abs
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    hn.eventually (eventually_ge_atTop ((B+1)^2)),
    (ht.add hy).eventually (ge_mem_nhds (by simpa using
      (show 0 < 2*β/1000 by positivity) : (0:ℝ) + 0 < 2*β/1000))] with n hh hp ht'
  have hl := (i n).length_pos
  refine ⟨hh,?_,?_⟩
  · rw [div_le_div_iff₀ hl (Real.sqrt_pos.mpr hl),one_mul]
    exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hp)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hl.le)
  intro y h
  apply (abs_sub_le _ ((i n).y/(i n).length) _).trans
  rw [← sub_div,abs_div,abs_of_pos hl]
  exact (add_le_add (div_le_div_of_nonneg_right h hl.le) le_rfl).trans ht'

theorem valid_box {hu : β ≤ 1/100000000} {j : Cutoff} {c : ℝ}
    (F : ShapeGauges W φ ψ m D j.length)
    (hp : holds F C H J R hu ν δ)
    (hi : Record.Corridor j.length j) (hc : |c| ≤ 2*Real.exp (2*j.length))
    (hB : (B+1)/j.length ≤ 1/Real.sqrt j.length)
    (hy : ∀ y, |y-j.y| ≤ B+1 → |y/j.length - 1| ≤ 2*β/1000)
    (z : Place) (hz : z ∈ box φ ψ W j.length_pos base B (source j c).2.clock δ ν) :
    certified F C H J R hu z := by
  have h := entry base hi hc
  have he := native_clock j.length_pos base h.1.2
  rw [h.2.1,h.2.2,VaryEndpoint.clock,Matrix.det_one,Real.sqrt_one,mul_one] at he
  refine hp _ hz.1 (fun a b => (hz.2.1 a b).trans hB) (hy _ ?_) ?_
  · rw [he]
    exact hz.2.2.1
  rw [state_law φ ψ W j.length_pos base hz.1]
  exact hz.2.2.2

end Sweep
end Critical.Shape
