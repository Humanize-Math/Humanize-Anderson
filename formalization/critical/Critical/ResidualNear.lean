import Critical.ResidualFar
import Critical.ResidualPatch

/-! The local proxy for two nearby probes. After freezing the
outer factors, one tail estimate pays for the entire change in
the middle multiplication. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsNearTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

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


theorem real_input (z : Ω) {u : Tape j} (hu : u 0 = φ.sample W i.ε z) :
    ∀ a, (u 0 a).im = 0 := by
  intro a
  rw [hu]
  exact φ.sample_real W i.ε z a

theorem born_near_point (h : Rapid (y.a.shortGreen y.s) w C κ) (hw : 0 < w)
    (ht : y.S=w^2) (hc : 0 ≤ C) (hf : Probe w x f) (hg : Probe w x' g)
    (hr : 4*w ≤ R) (hx : dist x x' ≤ R) (γ c : ℝ) (z : Ω) {u : Tape j}
    (hu : u 0 = φ.sample W i.ε z) :
    y.S*‖bornPair φ W i y γ c f g z -
       proxy (y.a.shortGreen y.s) γ c f g (splice x (12*R) R u)‖ ≤
      5*(C*Real.exp (-(κ*(R/w))))*
      (budget φ W i y γ c f z+budget φ W i y γ c g z) := by
  let v := splice x (12*R) R u
  let K := y.a.shortGreen y.s
  let Y := raw γ u
  let Δ := raw γ u-raw γ v
  let U := wave φ W i y γ f z
  let V' := wave φ W i y γ g z
  let t := C*Real.exp (-(κ*(R/w)))
  let H₀ := budget φ W i y γ c f z+budget φ W i y γ c g z
  have hh : 0 < R := by linarith only [hr,hw]
  have hi := real_input φ W i z hu
  have he : Y = freeNoise φ W i γ z := by unfold Y raw;rw [hu];rfl
  have ha : Y f = raw γ v f :=
    same_raw hh hi (hf.inside.mono (by linarith only [hr,hw] : w ≤ 12*R)) γ
  have hb : Y g = raw γ v g := by
    refine same_raw hh hi ?_ γ
    filter_upwards [hg.inside] with a ha hd
    apply ha
    intro ht'
    apply hd
    change dist a x ≤ 12*R
    change dist a x' ≤ w at ht'
    linarith only [ht',dist_triangle a x' x,dist_comm x' x,hx,hr,hw]
  have hz : Δ (cut x R U) = 0 := by
    rw [show Δ = raw γ u-raw γ v from rfl,ContinuousLinearMap.sub_apply,
      same_raw hh hi ((cut_inside x R U).mono (by linarith only [hh] : R/4 ≤ 12*R)) γ,sub_self]
  have hz' : ⟪cut x R U,((y.S:ℂ) • Δ : Op) V'⟫_ℂ = 0 := by
    have hc' (a b : H) : ⟪a,Δ b⟫_ℂ = ⟪Δ a,b⟫_ℂ := by
      have hv (l) : (v 0 l).im = 0 := by
        obtain ⟨r,_,_,he',_⟩ := real_patch x R hi l
        change v 0 l = _ at he'
        rw [he',Complex.mul_im,hi,Complex.ofReal_im];ring
      simp only [Δ,ContinuousLinearMap.sub_apply,inner_sub_right,inner_sub_left,raw,
        ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
        torusMultiplication_symmetric (u 0) (fun l => Complex.conj_eq_iff_im.mpr (hi l)),
        torusMultiplication_symmetric (v 0) (fun l => Complex.conj_eq_iff_im.mpr (hv l))]
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,hc',hz,inner_zero_left,mul_zero]
  have hn : ‖((y.S:ℂ) • Δ : Op) V'‖ ≤ ‖source φ W i y.S γ z V'‖ := by
    rw [source,← he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (raw_diff x R hi γ _) (norm_nonneg _)
  have ht' : 0 ≤ t := by unfold t; positivity
  have hc' : ‖source φ W i y.S γ z f‖^2 + ‖source φ W i y.S γ z V'‖^2 ≤ H₀ :=
    add_le_add (budget_terms φ W i y γ c f z).1 (budget_terms φ W i y γ c g z).2.2
  have hd : 0 ≤ H₀ := le_trans (by positivity) hc'
  rw [bilinear_eq,proxy,← he,form_difference ha hb]
  change y.S*‖⟪K (Y f),Δ (K (Y g))⟫_ℂ‖ ≤ 5*t*H₀
  rw [he,← Real.norm_of_nonneg y.positive.le,← Complex.norm_real,← norm_mul,
    ← inner_smul_right,← ContinuousLinearMap.smul_apply]
  exact (left_small hz' ht' (wave_cut φ W i y h hw ht hf.inside γ z R) hn hc').trans
    (by linarith only [mul_nonneg ht' hd])

end Residual

end Critical.Trajectory.FirstContact.Outer
