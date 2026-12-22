import Critical.TangentThirdMeasures

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3FixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3FixedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


variable {E₀ : Type} [MeasurableSpace E₀] {obs : UnitTorus → Ω → E₀}

theorem Quart.of_uniform (ha : 0 ≤ A) (hm : Measurable X)
    (hu : ∀ᵐ z ∂μ, ‖X z‖ ≤ A) : Quart P X A := by
  have hh : ∀ᵐ z ∂μ, (‖X z‖^2)^2 ≤ (A^2)^2 := by
    filter_upwards [hu] with z hz
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hz _) _
  have hi : Integrable (fun z => (‖X z‖^2)^2) μ := (integrable_const ((A^2)^2)).mono'
    ((hm.norm.pow_const _).pow_const _).aestronglyMeasurable
    (by filter_upwards [hh] with z hz; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  refine ⟨ha,hm,sq_nonneg _,fun z => sq_nonneg _,hm.norm.pow_const _,hi,?_⟩
  simpa using integral_mono_ae hi (integrable_const _) hh

/-- A common radius suffices when a differentiated insertion is already rare. -/
structure FixedCell (P : ProbabilityMeasure Ω) (obs : UnitTorus → Ω → E₀)
    (X : Ω → ℂ) (x v : UnitTorus) (A R t : ℝ) : Prop where
  cost : 0 < A
  meas : Measurable X
  uniform : ∀ᵐ z ∂(P : Measure Ω), ‖X z‖ ≤ A
  far : R ≤ dist x v → RMS P X (A*t)
  patch : dist x v ≤ R → ∃ F : E₀ → ℂ, Measurable F ∧ RMS P (X-F ∘ obs x) (A*t)

theorem FixedCell.moment (h : FixedCell P obs X x u A R t) : Quart P X A :=
  Quart.of_uniform h.cost.le h.meas h.uniform

theorem FixedCell.project (h : FixedCell P obs X x u A R t) (ht : 0 < t)
    (hu : dist x u ≤ R) : ∃ F : E₀ → ℂ, Measurable F ∧ Quart P (F ∘ obs x) (2*A) ∧
      RMS P (X-F ∘ obs x) (2*A*t) := by
  obtain ⟨F,hF,h₁⟩ := h.patch hu
  have hf : Measurable (F ∘ obs x) := by
    simpa only [Pi.sub_apply,sub_sub_cancel] using h.meas.sub h₁.meas
  have ha := h.cost
  have hm := (shrink_meas (2*A)).comp hf
  refine ⟨shrinkSlot (2*A) ∘ F, (shrink_meas _).comp hF,
    Quart.of_uniform (by positivity) hm (.of_forall fun z => ?_), ?_⟩
  · simp only [Function.comp_apply,shrinkSlot]
    split
    · assumption
    rw [norm_zero]
    positivity
  have hh : ∀ᵐ z ∂μ, ‖(X-(shrinkSlot (2*A) ∘ F) ∘ obs x) z‖ ≤ ‖(X-F ∘ obs x) z‖ := by
    filter_upwards [h.uniform] with z hz
    simp only [Pi.sub_apply,Function.comp_apply,shrinkSlot]
    split
    · exact le_rfl
    rename_i hb
    rw [sub_zero,norm_sub_rev]
    linarith only [hz,hb,norm_sub_norm_le (F (obs x z)) (X z)]
  have he := h₁.energy
  have hi := he.int.mono' (((h.meas.sub hm).norm.pow_const 2).aestronglyMeasurable)
    (by filter_upwards [hh] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hz _)
  refine ⟨h.meas.sub hm,by positivity,fun _ => norm_nonneg _,(h.meas.sub hm).norm,hi,?_⟩
  exact (integral_mono_ae hi he.int
    (hh.mono fun _ hz => pow_le_pow_left₀ (norm_nonneg _) hz 2)).trans
    (he.bound.trans (pow_le_pow_left₀ (by positivity) (by linarith only [mul_pos ha ht]) _))

def FixedIndep (P : ProbabilityMeasure Ω) (obs : UnitTorus → Ω → E₀) (R : ℝ) : Prop :=
  ∀ x y z : UnitTorus, 32*R ≤ dist x y → 32*R ≤ dist x z →
    IndepFun (obs x) (fun u => (obs y u,obs z u)) (P : Measure Ω)

theorem FixedCell.remote (hx : FixedCell P obs X x u A R t) (hy : FixedCell P obs Y y v B R t)
    (hz : FixedCell P obs Z z k C R t) (ht : 0 < t) 
    (hs : FixedIndep P obs R) (hu : dist x u ≤ R)
    (hv : dist y v ≤ R) (hk : dist z k ≤ R) (hxy : 32*R ≤ dist x y)
    (hxz : 32*R ≤ dist x z) : ‖τ₃ μ X Y Z‖ ≤ 84*A*B*C*t := by
  obtain ⟨F,hF,hf,h₁⟩ := hx.project ht hu
  obtain ⟨G,hG,hg,h₂⟩ := hy.project ht hv
  obtain ⟨J,hJ,hj,h₃⟩ := hz.project ht hk
  exact hx.moment.transfer hy.moment hz.moment hf hg hj h₁ h₂ h₃
    ((hs _ _ _ hxy hxz).comp hF
      ((hG.comp measurable_fst).prodMk (hJ.comp measurable_snd)))

theorem FixedCell.separate (hx : FixedCell P obs X x u A R t) (hy : FixedCell P obs Y y v B R t)
    (hz : FixedCell P obs Z z k C R t) (ht : 0 < t) (hr : 0 < R)
    (hs : FixedIndep P obs R) (h : 132*R ≤ reach x y z u v k) :
    ‖τ₃ μ X Y Z‖ ≤ 84*A*B*C*t := by
  have ha := hx.cost
  have hb := hy.cost
  have hc := hz.cost
  have hp := mul_pos (mul_pos (mul_pos ha hb) hc) ht
  rcases le_total R (dist x u) with h₁ | h₁
  · exact ((hx.far h₁).triple_bound hy.moment hz.moment).trans (by linarith only [hp])
  rcases le_total R (dist y v) with h₂ | h₂
  · rw [triple_swap]
    exact ((hy.far h₂).triple_bound hx.moment hz.moment).trans (by linarith only [hp])
  rcases le_total R (dist z k) with h₃ | h₃
  · rw [triple_tail,triple_swap]
    exact ((hz.far h₃).triple_bound hx.moment hy.moment).trans (by linarith only [hp])
  unfold reach at h
  have hyx := dist_comm y x
  have hzx := dist_comm z x
  have hzy := dist_comm z y
  by_cases a : 32*R ≤ dist x y
  · by_cases b : 32*R ≤ dist x z
    · exact hx.remote hy hz ht hs h₁ h₂ h₃ a b
    have d : 32*R ≤ dist y z := by linarith only [h,h₁,h₂,h₃,b,dist_triangle x z y,hzy,hr]
    rw [triple_swap]
    exact (hy.remote hx hz ht hs h₂ h₁ h₃ (by rwa [hyx]) d).trans_eq (by ring)
  have ed : 32*R ≤ dist z x := by linarith only [h,h₁,h₂,h₃,a,hzx,hr]
  have d : 32*R ≤ dist z y := by linarith only [h,h₁,h₂,h₃,a,dist_triangle x y z,hzy,hr]
  rw [triple_tail,triple_swap]
  exact (hz.remote hx hy ht hs h₃ h₁ h₂ ed d).trans_eq (by ring)

end Residual
end Critical.Trajectory.FirstContact.Outer
