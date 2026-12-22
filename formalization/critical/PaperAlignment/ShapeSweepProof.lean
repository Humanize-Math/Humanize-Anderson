import PaperAlignment.ShapeSweepCriterion

/-! Passage from uniform finite parameters on the shape segment to
the comparison of two arbitrary fixed endpoints. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepProofFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def uniformData (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ν : Law) : Prop :=
  ∃ (β : ℝ) (q : Seed.Plan β) (m : Method q.setup) (D C H J R δ : ℝ)
    (hu : β ≤ 1/100000000), 1 ≤ C ∧ 0 ≤ H ∧ 0 < δ ∧
    ∀ᶠ L in atTop, ∃ F : ShapeGauges W φ ψ m D L, holds F C H J R hu ν δ

theorem single_run (u t : ℝ) (hw : uniformData φ ψ W (laws φ W u t)) :
    ∃ (i : ℕ → Cutoff) (r : ℕ → ℕ) (e : ℕ → ℝ) (B : ℝ),
    Tendsto i atTop (Cutoff.approach u) ∧
    Tendsto (fun n => (r n:ℝ)*(3*e n)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 < r n ∧
      ∀ base : Frame, base.i.length ≠ (i n).length →
      (physical (i n).length_pos base).advance φ ψ W (source (i n) (atMass φ W (i n) t))
        (price B) (e n) (r n) := by
  obtain ⟨β,q,m,D,C,H,J,R,δ,hu,hC,hH,hδ,hd⟩ := hw
  obtain ⟨i,hi⟩ := Cutoff.exists_sequence u
  let α : ℝ := 1/100000000
  let B := ShapeSolve.price C H
  let M := max C (66*kernelCost + 4*Seed.View.D q + (testModes.constant+2)) + 1
  let e (n : ℕ) := M * Real.exp (-5*α*(i n).length)
  have hc : C < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hp : 0 < M := zero_lt_one.trans_le (hC.trans hc.le)
  have hl := Cutoff.length_tendsto.comp hi
  have he : Tendsto e atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hl.const_mul_atTop (show 0 < 5*α by unfold α; norm_num))
    simpa only [e,Function.comp_def,neg_mul,mul_zero] using hh.const_mul M
  have hs : Tendsto (fun n => ((1:ℕ):ℝ)*(3*e n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (he.const_mul 3).const_mul ((1:ℕ):ℝ)
  refine ⟨i,fun _ => 1,e,B,hi,hs,?_⟩
  let ν := laws φ W u t
  have hx := (Paper.BL.homeo.symm.continuous.tendsto _).comp (source_limit φ W u t hi)
  have hlim := ((tendsto_const_nhds (x := Paper.BL.homeo.symm ν)).dist hx).add hs
  have hε := hlim.eventually (gt_mem_nhds
    (by rw [dist_self,add_zero]; exact hδ : dist (Paper.BL.homeo.symm ν) (Paper.BL.homeo.symm ν) + 0 < δ))
  obtain ⟨ε,hε'⟩ := Freeze.tolerance (show 0 < 10*q.δ from by have := q.pos; positivity)
  have hr : Tendsto (fun n => 1/Real.sqrt (i n).length) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,Function.comp_apply] using
      hl.inv_tendsto_atTop.sqrt
  filter_upwards [hε,source_interior φ W u t hi,box_scales hi q.beta (price B),hl.eventually hd,
    hl.eventually (tape_ready W φ ψ m D hu),hl.eventually (eventually_ge_atTop B),
    hl.eventually (eventually_ge_atTop (64:ℝ)),hr.eventually (ge_mem_nhds hε'.positive)] with
    n hnear hsrc hscale hgood ht hB hL hroot
  obtain ⟨F,hF⟩ := hgood
  refine ⟨by decide,?_⟩
  intro base hbase
  obtain ⟨h₁,h₂,h₃⟩ := entry base hsrc.1 hsrc.2
  have hn : 0 ≤ e n := mul_nonneg hp.le (Real.exp_pos _).le
  refine full_advance (r := 1) (α := α) (ν := ν) (δ := δ) h₁ h₃ hbase hn ?_ hu (ht F)
    hL hB hC (by norm_num [α,Critical.Budget.tau,Critical.Budget.a])
    (zero_le_one.trans (Seed.View.one q)) (by norm_num [α]) ?_ ?_ hε' hroot
    (ShapeSolve.price_pos (zero_le_one.trans hC) hH).le hscale.1
    (valid_box F hF hsrc.1 hsrc.2 hscale.2.1 hscale.2.2)
  · rw [Experiment.law,show (physical (i n).length_pos base).time
      (source (i n) (atMass φ W (i n) t)) = 0 by rfl,show mix φ ψ 0 = φ by simp [mix],
      Frame.at_one _ φ W h₃,h₂]
    exact hnear
  · exact mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
      (Real.exp_pos _)
  exact mul_le_mul_of_nonneg_right hc.le (Real.exp_pos _).le

theorem compare (u : ℝ) (h : ∀ t, uniformData φ ψ W (laws φ W u t)) :
    BoundedComparison φ ψ W u :=
  runs.comparison (fun t => single_run u t (h t))

end Sweep
end Critical.Shape
