import Critical.OriginTouchChord

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchFlowTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise Shield.RollingNoise.Six

def drag (d : JetSplit φ) (γ b : ℝ) (z : Ω) : Op :=
  ((b/(2*γ^2):ℝ):ℂ) • freeNoise φ W i γ z +
      (d.a:ℂ) • freeNoise d.up W i γ z - (d.b:ℂ) • freeNoise d.down W i γ z

theorem drag_eq (d : JetSplit φ) (hg : 0 < γ) (b : ℝ) (z : Ω) :
    drag φ W i d γ b z =
      ((b/(2*γ):ℝ):ℂ) • torusMultiplication (φ.sample W i.ε z) +
      (γ:ℂ) • torusMultiplication
        (d.a • d.up.sample W i.ε z - d.b • d.down.sample W i.ε z) := by
  let X := d.up.sample W i.ε z
  let Y := d.down.sample W i.ε z
  have he : torusMultiplication (d.a • X-d.b • Y) =
      (d.a:ℂ) • torusMultiplication X-(d.b:ℂ) • torusMultiplication Y := by
    change torusMultiplicationCLM (d.a • X-d.b • Y) = _
    rw [map_sub,← Complex.coe_smul d.a X,← Complex.coe_smul d.b Y,map_smul,map_smul]
    rfl
  have hh : b/(2*γ^2)*γ = b/(2*γ) := by field_simp;ring
  rw [drag,he,add_sub_assoc]
  simp only [freeNoise,smul_sub]
  rw [← mul_smul,← Complex.ofReal_mul,hh,smul_comm (d.a:ℂ) (γ:ℂ),smul_comm (d.b:ℂ) (γ:ℂ)]

theorem drag_limit {Z : Ω → Surface r} (d : JetSplit φ)
    (hc : Coupled φ W Z) (hr : 0 < r) (hi : r < i.ε) (hg : 0 < γ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] 0)) (hh : ∀ n, regular i r γ b (t n)) :
    ∀ᵐ z ∂μ,
      Tendsto (fun n => freshAt φ W i γ b (t n) z) atTop (𝓝 (freeNoise φ W i γ z)) ∧
      Tendsto (fun n => movingStep φ W i γ b (t n) z) atTop (𝓝 (drag φ W i d γ b z)) := by
  let u : Range r := ⟨i.ε,hi.le,i.small.le⟩
  let x (n) : Range r := ⟨i.ε*Real.exp (-t n),Set.Ioo_subset_Icc_self (hh n).2.1⟩
  have ht' : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hm : HasDerivAt (fun h : ℝ => i.ε * Real.exp (-h)) (-i.ε) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp.const_mul i.ε)
  have he : Shield.Chord t (fun n => (x n : ℝ)) (fun _ => (u:ℝ)) (u:ℝ) (-i.ε) := by
    refine ⟨.of_forall (fun n => (hh n).1),?_,tendsto_const_nhds,?_⟩
    · simpa only [Function.comp_def,neg_zero,Real.exp_zero,mul_one] using
        hm.continuousAt.tendsto.comp ht'
    · simpa only [Function.comp_def,zero_add,neg_zero,Real.exp_zero,mul_one] using
        hm.tendsto_slope_zero.comp ht
  filter_upwards [hc.chord (x:=x) (y:=fun _ => u) (u:=u) he,
    d.sample_eq hr hc u hi] with z hz hd
  have h₀ : Tendsto (fun n => φ.sample W (i.ε*Real.exp (-t n)) z)
      atTop (𝓝 (φ.sample W i.ε z)) := hz.fst
  have h₁ := hz.vel
  change (-i.ε) • Z z (u,u) = _ at hd
  rw [hd] at h₁
  have h₂ := (Complex.continuous_ofReal.tendsto γ).comp ((move_limit hg b).comp ht')
  have h₃ := (Complex.continuous_ofReal.tendsto _).comp ((ratio_limit hg b).comp ht')
  have hc' : Continuous (fun X : FieldSample => torusMultiplication X) :=
    torusMultiplicationCLM.continuous
  rw [drag_eq φ W i d hg]
  exact ⟨h₂.smul ((hc'.tendsto _).comp h₀),
    (h₃.smul tendsto_const_nhds).add (h₂.smul ((hc'.tendsto _).comp h₁))⟩
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

