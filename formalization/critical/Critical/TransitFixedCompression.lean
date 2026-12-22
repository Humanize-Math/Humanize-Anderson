import Critical.TransitFixedSource
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedCompressionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

open Method.MeanPath

def insertion (v : Input) (D : UnitTorusOperator) : Readout.Hamiltonian :=
  kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype

/-- Only the physical kinetic change and the bounded field enter this
form. The shift of the reference is absorbed in the right hand side. -/
theorem insertion_eq (v : Input) (D : UnitTorusOperator) :
    Screen.form (insertion v D) = fun u =>
      Screen.form (kineticJet v.2.1) u + Local.quad D (u:UnitTorusL2) := by
  ext u
  simp only [insertion,Screen.form,Local.quad,LinearMap.add_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,Submodule.subtype_apply,inner_add_left,Complex.add_re]

include hj ha in
theorem relative :
    Local.RelativeInsertion a (h.frozenLayer j z) (t₀) (insertion v D)
      (formPrice (t₀) (δ₀) (q.setup.potential/s.startTime) v D) := by
  intro u
  let t := s.grid.t (j+1)
  let E := Local.energy h.symbol (h.frozenLayer j z) t u
  let f := (u:UnitTorusL2)
  let δ := 10*q.setup.δ
  let M := q.setup.potential/s.startTime
  have ht : 0 < t := s.grid.pos _
  have hd : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  have hL : δ/t * ‖f‖^2 ≤ E := h.frozen_gap hj z u
  have hn : ‖f‖^2 ≤ t/δ * E :=
    (le_of_eq (show ‖f‖^2 = t/δ*(δ/t*‖f‖^2) by field_simp; ring)).trans
      (mul_le_mul_of_nonneg_left hL (by positivity))
  have hp := (Local.quad_bound ((h.frozenStage j).V (restore W z)) f).trans
    (mul_le_mul (h.frozen_bounded hj.le _) hn (sq_nonneg _) hm)
  have he : VaryMatrix.kinetic h.cube t u ≤ (1+M*(t/δ))*E := by
    have heq : E = _ := VaryMatrix.split (restore W z) h.cube (h.frozen_stage_principal j) t u
    rw [add_mul,one_mul,mul_assoc M]
    have hr : -M*(t/δ*E) ≤ Local.quad ((h.frozenStage j).V (restore W z)) f := by
      rw [neg_mul]
      exact (abs_le.mp hp).1
    change E = VaryMatrix.kinetic h.cube t u + Local.quad ((h.frozenStage j).V (restore W z)) f at heq
    linarith only [hr,heq]
  have hB : ‖D‖ ≤ 128*‖kinetic v.2.1‖/t+‖D‖ :=
    le_add_of_nonneg_left (by positivity)
  have he' : E ≤ Local.energy a (h.frozenLayer j z) t u := ha.level ht _ u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (formPrice_nonneg ht hd hm v D))
  change |(⟪kineticJet v.2.1 u + D f,f⟫_ℂ).re| ≤ formPrice t δ M v D * E
  rw [inner_add_left,Complex.add_re,formPrice,add_mul,mul_assoc (8*‖kinetic v.2.1‖),
    mul_assoc (128*‖kinetic v.2.1‖/t+‖D‖)]
  exact (abs_add_le _ _).trans (add_le_add ((kinetic_relative h.cube ht v.2.1 u).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) ((Local.quad_bound _ f).trans
    (mul_le_mul hB hn (sq_nonneg _) (by positivity))))

def slope (h : s.Room w) (a : HeatSymbol) (j : ℕ) (z : ℕ → Ω) (v : Input)
    (D : UnitTorusOperator) (S : Set UnitTorus) (p : UnitTorusL2) :=
  Local.derivative a (h.frozenLayer j z) (s.grid.t (j+1)) (10*q.setup.δ) S p
    (Screen.form (insertion v D))

theorem full :
    -(Screen.form (insertion v D) (vector h hj z ha f))/(t₀) =
      (c₀).base^2*(⟪sandwich (c₀) z v.2.1 D (adjusted h hj z ha f),
        adjusted h hj z ha f⟫_ℂ).re/(t₀) := by
  let g := adjusted h hj z ha f
  have he : lift (c₀) z g = vector h hj z ha f := adjusted_lift h hj z ha f
  have hb := (c₀).base_pos
  rw [← he,sandwich_pairing]
  change -(⟪kineticJet v.2.1 (lift (c₀) z g) + D ((c₀).G z g),(c₀).G z g⟫_ℂ).re / (t₀) = _
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (sq_pos_of_pos hb).ne']

theorem compression {S : Set UnitTorus} {ε r : ℝ} (he : 0 ≤ ε)
    (hr : 0 < r) (hr' : r ≤ 1) (hl : ε*t₀ < r^2)
    (hc : Local.Ritz a (h.frozenLayer j z) (t₀) ε S Set.univ f) :
    |slope h a j z v D S f -
      (c₀).base^2*(⟪sandwich (c₀) z v.2.1 D (adjusted h hj z ha f),
        adjusted h hj z ha f⟫_ℂ).re/(t₀)| ≤
      formPrice (t₀) (δ₀) (q.setup.potential/s.startTime) v D *
        (2+4*(‖f‖^2 * t₀/(δ₀) + 1))*r/(t₀) := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.frozenLayer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.frozenLayer j z v⟫_ℂ :=
    (h.frozenStage j).symmetric (restore W z)
  have hg := lower h hj z ha
  have hp := formPrice_nonneg ht hd (div_nonneg q.setup.bound s.startTime_pos.le) v D
  have hc' := hc.compare ht hd he hg
  rw [Local.reading,Local.reading,Local.global_trial ht hd hg hs (solved h hj z ha f),
    div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne'] at hc'
  have hu := (relative h hj z ha v D).compare ht hd hg hr hr' hp hs (solved h hj z ha f)
    (lt_of_le_of_lt (sub_le_iff_le_add'.mpr hc') hl)
  rw [slope,← full h hj z ha v D f,neg_div,sub_neg_eq_add]
  exact hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (Local.cost f ht hd hg _) le_rfl) (by norm_num))) hp) hr.le) ht.le)

end Reference
end Critical.Shield.Frozen
