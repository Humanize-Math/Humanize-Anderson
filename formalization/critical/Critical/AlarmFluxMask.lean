import Critical.AlarmFluxSamples
import Critical.AlarmMaskPhysical

/-! Exact jump of both operators. All pairings reduce to the same
positive inserted form. One extra screened inverse appears in each
of the two marked terms. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


section Difference
variable {a : RealAxis.HeatSymbol} {d e : Kinetic} {s δ : ℝ}
    (p : Medium a d s δ) (r : Medium a e s δ) (hd : d.D = e.D)

include hd

theorem delta (u : UnitTorusL2) :
    p.state u = r.state u - p.step.R ((p.U-r.U) (r.state u)) := by
  have he : r.step.R-p.step.R = p.step.R*(p.U-r.U)*r.step.R := by
    have hg : p.step.R-r.step.R = p.step.R*(-(p.U-r.U))*r.step.R := by
      apply inverse_step p.step.eqn r.step.eqn
      intro f
      change e.D f + r.U f + Screen.corr a s f = d.D f + p.U f + Screen.corr a s f +
        -(p.U f-r.U f)
      rw [hd]
      abel
    rw [mul_neg,neg_mul] at hg
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hg).trans (neg_neg _))
  have hv : p.step.R (p.U u) - r.step.R (r.U u) =
      p.step.R ((p.U-r.U) (r.state u)) := by
    calc
      _ = p.step.R ((p.U-r.U) u) - (r.step.R-p.step.R) (r.U u) := by
        simp only [ContinuousLinearMap.sub_apply,map_sub]
        abel
      _ = _ := by
        rw [he,Medium.state,map_sub (p.U-r.U),map_sub]
        rfl
  rw [← hv, Medium.state,Medium.state]
  abel

theorem ordinary_delta (u v : UnitTorusL2) :
    ⟪u,(p.effective-r.effective) v⟫_ℂ =
      -⟪p.state u,(p.U-r.U) (r.state v)⟫_ℂ := by
  have h : (p.effective-r.effective) v =
      -((p.U-r.U) (r.state v)) + p.U (p.step.R ((p.U-r.U) (r.state v))) := by
    rw [ContinuousLinearMap.sub_apply,p.act,r.act,delta p r hd,map_sub p.U,
      ContinuousLinearMap.sub_apply p.U]
    abel
  rw [h,inner_add_right,inner_neg_right,← p.symm,← p.R_symm,
    show p.state u = u-p.step.R (p.U u) by rfl,inner_sub_left]
  abel

theorem mark_delta (u v : UnitTorusL2) :
    ⟪p.state u,p.state v⟫_ℂ - ⟪r.state u,r.state v⟫_ℂ =
      -⟪p.step.R (p.state u),(p.U-r.U) (r.state v)⟫_ℂ -
      ⟪p.state u,(p.U-r.U) (r.step.R (r.state v))⟫_ℂ := by
  have he : ∀ a b, ⟪(p.U-r.U) a,b⟫_ℂ = ⟪a,(p.U-r.U) b⟫_ℂ := by
    intro a b
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,
      inner_sub_right,p.symm,r.symm]
  have hu : p.state u - r.state u = -r.step.R ((p.U-r.U) (p.state u)) := by
    rw [delta r p hd.symm,← neg_sub p.U r.U,ContinuousLinearMap.neg_apply,map_neg]
    abel
  have hv : p.state v - r.state v = -p.step.R ((p.U-r.U) (r.state v)) := by
    rw [delta p r hd]
    abel
  calc
    _ = ⟪p.state u,p.state v-r.state v⟫_ℂ + ⟪p.state u-r.state u,r.state v⟫_ℂ := by
      rw [inner_sub_left,inner_sub_right]
      abel
    _ = _ := by rw [hu,hv,inner_neg_left,inner_neg_right,r.R_symm,he,p.R_symm,← sub_eq_add_neg]

end Difference

def jump (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (mode : Bool)
    (ω : Space Ω) : UnitTorusOperator :=
  field b (j+1) mode (tick b (j+1)) ω - field b j mode (tick b (j+1)) ω

theorem jump_pair (hr : b.p.Origin W φ L B) (hj : j < b.j) (ω : Space Ω)
    (mode : Bool) (u v : UnitTorusL2)
    (p : Stage b.p.a ((b.p.pre (j+1)).A ω) (radiusTime (tick b (j+1))) (10*q.setup.δ))
    (r : Stage b.p.a ((b.p.pre j).A ω) (radiusTime (tick b (j+1))) (10*q.setup.δ)) :
    let T := b.half W hr.regular ω (b.j-(j+1))
    let l := (medium p).state u
    let h := (medium r).state v
    b.time * (⟪u,jump b j mode ω v⟫_ℂ).re =
      if mode then -⟪T (p.R l),T h⟫_ℝ - ⟪T l,T (r.R h)⟫_ℝ else -⟪T l,T h⟫_ℝ := by
  intro T l h
  have hd := (principal hr (j+1)).trans (principal hr j).symm
  have he (f g : UnitTorusL2) :
      ⟪T f,T g⟫_ℝ = b.time * (⟪f,((medium p).U - (medium r).U) g⟫_ℂ).re := by
    have h₀ := b.half_pair hr.regular hr ω (b.j-(j+1)) f g
    rw [show b.j-(b.j-(j+1)) = j+1 by omega,show b.j-(b.j-(j+1)+1) = j by omega] at h₀
    exact h₀
  cases mode
  · rw [jump,(compatible hr p).2,(compatible hr r).2]
    change b.time * (⟪u,((medium p).effective-(medium r).effective) v⟫_ℂ).re = -⟪T l,T h⟫_ℝ
    rw [ordinary_delta _ _ hd,Complex.neg_re,mul_neg,he]
  · rw [jump,ContinuousLinearMap.sub_apply,inner_sub_right,state_pair hr p,state_pair hr r,
        mark_delta _ _ hd,Complex.sub_re,Complex.neg_re,mul_sub,mul_neg]
    simpa only [if_true] using congrArg₂ (fun x y : ℝ => -x-y)
      (he (p.R l) h).symm (he l (r.R h)).symm

end Flux
end Critical.Shield.Alarm

