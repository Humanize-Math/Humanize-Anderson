import PaperAlignment.FormTemperature

/-! Change the fixed heat parameter without changing the marked
scalar. This step uses the physical gap on each earlier layer. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 1800000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {α J : ℝ} {a : TestingScale (windows v z)}

set_option maxRecDepth 3500


variable {θ u : ℝ} {D : ℕ → RealOp} {ρ : ℕ → ℕ}

theorem change_heat
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (ha : 0 < α) (hθ : 0 < θ) (hu : 0 ≤ u)
    (hi : ∀ j f g,
      Tendsto (fun n => ⟪x.perturbed ha.le f (j,n),x.perturbed ha.le g (j,n)⟫_ℝ)
        atTop (𝓝 ⟪f,D j g⟫_ℝ))
    (ho : ∀ f g, Tendsto (fun j => ⟪f,D j g⟫_ℝ) atTop (𝓝 (u*⟪f,g⟫_ℝ)))
    (f g : EuclideanRealL2) :
    Tendsto (fun p => ⟪x.perturbed hθ.le f p,x.perturbed hθ.le g p⟫_ℝ)
      rareIteratedLimit (𝓝 (u*⟪f,g⟫_ℝ)) := by
  let a := x.testing hp hj 1 ha.le
  let b := x.testing hp hj 1 hθ.le
  have ha' : x.Aligned 1 a := ⟨ha,fun _ => rfl⟩
  have hb' : x.Aligned 1 b := ⟨hθ,fun _ => rfl⟩
  let U := x.distorted 1 b false
  have h₀ (e : EuclideanRealL2) : Tendsto (fun p => ‖U p e‖^2)
      rareIteratedLimit (𝓝 (u*‖e‖^2)) := by
    have ht : Tendsto (fun p => ⟪x.perturbed ha.le e p,x.perturbed ha.le e p⟫_ℝ)
        rareIteratedLimit (𝓝 (u*⟪e,e⟫_ℝ)) :=
      tendsto_rareIteratedLimit_of_fixed_limits (fun j => hi j e e) (ho e e)
    simp only [real_inner_self_eq_norm_sq] at ht
    have h₁ : Tendsto (fun p => ‖x.distorted 1 a false p e‖)
        rareIteratedLimit (𝓝 (Real.sqrt u*‖e‖)) := by
      simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hu,perturbed_eq ha'] using ht.sqrt
    have h₂ : Tendsto (fun p => x.distorted 1 a false p e-U p e) rareIteratedLimit (𝓝 0) := by
      simpa only [sub_sub_sub_cancel_right,sub_zero] using
        (ha'.approx hr e).sub (hb'.approx hr e)
    have h₃ : Tendsto (fun p => ‖U p e‖) rareIteratedLimit (𝓝 (Real.sqrt u*‖e‖)) := by
      refine h₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
        (show Tendsto (fun p => ‖x.distorted 1 a false p e-U p e‖)
          rareIteratedLimit (𝓝 0) by simpa using h₂.norm))
      rw [Real.dist_eq]
      exact abs_norm_sub_norm_le _ _
    simpa only [mul_pow,Real.sq_sqrt hu] using h₃.pow 2
  have h := (((h₀ (f+g)).sub (h₀ f)).sub (h₀ g)).div_const 2
  rw [norm_add_sq_real,show (u*(‖f‖^2 + 2*⟪f,g⟫_ℝ + ‖g‖^2)-u*‖f‖^2-u*‖g‖^2)/2 =
    u*⟪f,g⟫_ℝ by ring] at h
  refine h.congr' (.of_forall fun p => ?_)
  rw [map_add,norm_add_sq_real]
  change _ = ⟪x.perturbed hb'.pos.le f p,x.perturbed hb'.pos.le g p⟫_ℝ
  rw [perturbed_eq hb',perturbed_eq hb']
  unfold U
  ring

theorem limit_full_marks (hθ : 0 < θ) (hm : StrictMono ρ)
    (hi : ∀ j f g,
      Tendsto (fun n => ⟪x.response hθ f j (ρ n),x.response hθ g j (ρ n)⟫_ℝ)
        atTop (𝓝 ⟪f,D j g⟫_ℝ))
    (ho : ∀ f g, Tendsto (fun p => ⟪x.perturbed hθ.le f p,x.perturbed hθ.le g p⟫_ℝ)
      rareIteratedLimit (𝓝 (u*⟪f,g⟫_ℝ)))
    (f g : EuclideanRealL2) :
    Tendsto (fun j => ⟪f,D j g⟫_ℝ) atTop (𝓝 (u*⟪f,g⟫_ℝ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine iterated_outer (a := fun p => ⟪x.perturbed hθ.le f (p.1,ρ p.2),
    x.perturbed hθ.le g (p.1,ρ p.2)⟫_ℝ) (fun j => hi (j+1) f g) ?_
  refine rareIteratedLimit_tendsto_iff.mpr fun ε hε => ?_
  filter_upwards [rareIteratedLimit_tendsto_iff.mp (ho f g) ε hε] with j hj
  exact hm.tendsto_atTop.eventually hj

end Series
end Critical.Shield.Alarm