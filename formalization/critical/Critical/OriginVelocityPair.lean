import Critical.OriginVelocityState

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovPairTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {y}


open Shield (testing)

theorem inside_expand {D E : ℝ} (hf : Inside f x' D)
    (hx : dist x x' + D ≤ E) : Inside f x E := by
  filter_upwards [hf] with u hu he
  refine hu (fun ha => he ?_)
  rw [dist_comm] at hx
  exact (dist_triangle u x' x).trans ((add_le_add (show dist u x' ≤ D from ha) le_rfl).trans (by rwa [add_comm]))

def variation (y : Contact Ω δ) (M : Op) (z : Ω) (f g : H) :=
  ⟪state y z f, M (state y z g)⟫_ℂ

def stencil (y : Contact Ω δ) (M : Op) (z : Ω) (x x' : UnitTorus) (R : ℝ) (f g : H) :=
  ⟪localState y z x R f, M (localState y z x' R g)⟫_ℂ

theorem form_bound (hM : w^2*‖M‖ ≤ J) (hf : ‖f‖ ≤ w^2*A) (hg : ‖g‖ ≤ w^2*B) :
    ‖⟪f,M g⟫_ℂ‖ ≤ w^2*J*A*B := by
  have ha := (norm_nonneg _).trans hf
  have hb : 0 ≤ B ∨ w = 0 := by
    rcases eq_or_ne w 0 with h|h
    · exact .inr h
    · exact .inl (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hg) (sq_pos_of_ne_zero h))
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul hf
    ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
    (norm_nonneg _) ha).trans ?_)
  rw [show w^2*A*(‖M‖*(w^2*B)) = (w^2*A*B)*(w^2*‖M‖) by ring,
    show w^2*J*A*B = w^2*A*B*J by ring]
  rcases hb with hb|hb
  · exact mul_le_mul_of_nonneg_left hM (mul_nonneg ha hb)
  · simp [hb]

def magnitude (J B δ : ℝ) := J*(statePrice B δ)^2
def accuracy (J B C δ : ℝ) := 2*J*statePrice B δ*distancePrice B C δ

theorem Frame.variation_size (h : Frame y w B C κ) (z : Ω)
    (hM : w^2*‖M‖ ≤ J) (hf : Probe w x f) (hg : Probe w x' g) :
    ‖variation y M z f g‖ ≤ w^2*magnitude J B δ :=
  (form_bound hM (h.size z hf) (h.size z hg)).trans_eq (by unfold magnitude;ring)

theorem Frame.stencil_size (h : Frame y w B C κ) (z : Ω)
    (hM : w^2*‖M‖ ≤ J) (hf : Probe w x f) (hg : Probe w x' g) :
    ‖stencil y M z x x' R f g‖ ≤ w^2*magnitude J B δ :=
  (form_bound hM (h.local_size z hf R) (h.local_size z hg R)).trans_eq (by unfold magnitude;ring)

theorem Frame.variation_error (h : Frame y w B C κ) (z z' : Ω)
    (hM : w^2*‖M‖ ≤ J) (hf : Probe w x f) (hg : Probe w x' g) (hr : 8*w ≤ R)
    (hl : ∀ u, Inside u x (3*R) → y.b.V z u = y.b.V z' u)
    (hl' : ∀ u, Inside u x' (3*R) → y.b.V z u = y.b.V z' u) :
    ‖variation y M z f g - stencil y M z' x x' R f g‖ ≤
      w^2*(accuracy J B C δ*Real.exp (-(κ*(R/w)))) := by
  have hh (a b c d : H) : ⟪a,M b⟫_ℂ - ⟪c,M d⟫_ℂ =
      ⟪a-c,M b⟫_ℂ + ⟪c,M (b-d)⟫_ℂ := by rw [inner_sub_left,map_sub,inner_sub_right];abel
  have h₁ := h.local_error z z' hf hr hl
  have h₂ := h.local_error z z' hg hr hl'
  rw [mul_assoc (w^2)] at h₁ h₂
  rw [variation,stencil,hh]
  exact (norm_add_le _ _).trans ((add_le_add
    (form_bound hM h₁ (h.size z hg))
    (form_bound hM (h.local_size z' hf R) h₂)).trans_eq (by unfold accuracy;ring))

theorem Frame.variation_far (h : Frame y w B C κ) (z : Ω)
    (hM : w^2*‖M‖ ≤ J) (hf : Probe w x f) (hg : Probe w x' g) (hr : 8*w ≤ R)
    (hp : Travels M w) (hx : R ≤ dist x x') :
    ‖variation y M z f g‖ ≤ w^2*(accuracy J B C δ*Real.exp (-(κ*(R/w)))) := by
  have hw := h.lower
  have hh := h.variation_error z z hM hf hg hr (fun _ _ => rfl) (fun _ _ => rfl)
  have he := (localState_inside (y:=y) z hf hr hw).disjoint (hp _ _ _
    (localState_inside (y:=y) z hg hr hw)) (by linarith only [hr,hx,hw])
  rwa [stencil,he,sub_zero] at hh

end Residual
end Critical.Trajectory.FirstContact.Outer

