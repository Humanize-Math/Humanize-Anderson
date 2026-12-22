import Critical.TangentThirdSurface
import Critical.TangentThirdRows

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3AssembleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3AssembleTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Touch
open Shield.Method.Vary.Gauge.Shot (Scale)
namespace ThirdLocal
variable {Λ : Ω → ℝ} {a b d m n : ℤ}


theorem scale_down {X : ℂ} {s : ℝ} (hs : 0 < s) {d a : ℝ}
    (h : ‖(s:ℂ)*X‖ ≤ s^2*d*a) : ‖X‖ ≤ s*(d*a) := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hs

theorem Routine.mono {f g : Ω → Prop} (h : Routine P t f) (hfg : ∀ z, f z → g z) :
    Routine P t g := by
  obtain ⟨E,hs,hh,hp⟩ := h
  exact ⟨E,hs,hh,fun z hz => hfg z (hp z hz)⟩

omit [MeasurableSpace Ω] in
theorem note_sub (U V : Ω → Op) (i j : I) :
    note (U-V) i j = note U i j-note V i j := by
  ext1 z
  simp only [note,Pi.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_right]

theorem Arrange.terms (h : Arrange P S Λ t w D L κ) (p : Seed.Cover w)
    (hu : Surface P S Λ U t w D κ 80 900)
    (hv : Surface P S Λ V t w D κ 80 900)
    (hq : Surface P S Λ Q t w D κ 80 900)
    (ha : 0 ≤ A) (ha' : 256+A ≤ t) (hb : 0 ≤ B) (hb' : B ≤ t)
    (hc : ∀ {x y f g}, Probe w x f → Probe w y g →
      Routine P t (fun z => Trio (((w^2:ℝ):ℂ)*slab U f g z)
        (((w^2:ℝ):ℂ)*slab V f g z) (((w^2:ℝ):ℂ)*slab Q f g z) (w^2) (t^(-44:ℤ)) A B))
    (i j : I) : Witnesses P S p (note U i j) (note V i j) (note Q i j) (t^(-42:ℤ)) L κ := by
  have ht := h.big
  have hs := sq_pos_of_pos h.lower
  have h₀ := pure_rate (n:=-44) ht
  have hx : t^(-44:ℤ) ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ h₀.unit (by decide : (-44:ℤ) ≤ 0)
  have he := hu.sub hv (A:=81) (B:=901) (by decide) (by decide) (by decide) (by decide)
  have hj := he.sub hq (A:=82) (B:=902) (by decide) (by decide) (by decide) (by decide)
  have h₂ : Scale t (-84-1) (A*(t^(-44:ℤ))^2) :=
    (h₀.sq.times A ha (by linarith only [ha'])).widen (by decide)
  have h₃ : Scale t (-126-1) (B*(t^(-44:ℤ))^3) := by
    rw [pow_succ]
    exact ((h₀.sq.mul h₀).times B hb hb').widen (by decide)
  refine ⟨h.pieces p hu (by decide) (by decide)
      (h₀.times (256+A) (by positivity) ha') (by decide) ?_ i j,
    h.pieces p hv (by decide) (by decide)
      (h₀.times 256 (by norm_num) (by linarith only [ha,ha'])) (by decide) ?_ i j,?_,?_⟩
  · intro x y f g hf hg
    exact (hc hf hg).mono fun _ hz => scale_down hs (hz.full ha h₀.nn hx)
  · intro x y f g hf hg
    exact (hc hf hg).mono fun _ hz => scale_down hs hz.linear
  · rw [← note_sub, sq,← zpow_add₀ h₀.pos.ne']
    refine h.pieces p he (by decide) (by decide) h₂ (by decide) ?_ i j
    intro x y f g hf hg
    refine (hc hf hg).mono fun z hz => ?_
    have hh := hz.quadratic
    rw [← mul_sub] at hh
    simpa only [slab,Pi.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_right] using
      scale_down hs hh
  · rw [← note_sub,← note_sub,pow_succ,sq,← zpow_add₀ h₀.pos.ne',← zpow_add₀ h₀.pos.ne']
    refine h.pieces p hj (by decide) (by decide) h₃ (by decide) ?_ i j
    intro x y f g hf hg
    refine (hc hf hg).mono fun z hz => ?_
    have hh := hz.cubic
    rw [← mul_sub,← mul_sub] at hh
    simpa only [slab,Pi.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_right] using
      scale_down hs hh

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
