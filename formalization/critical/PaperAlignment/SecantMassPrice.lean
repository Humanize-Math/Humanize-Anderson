import PaperAlignment.SecantSite
import PaperAlignment.CommonAcrossMass

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



open Reset
variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}

theorem face_prefix {a : Course (Space Ω) m} {i : ℕ} {u t : ℝ} (ht : t ≤ u)
    (hi : Face a t i) (h : Through a P u R) :
    StrictPrefix a P i t (5*R+1) := by
  intro j hj y hy hy'
  exact (h j (hj.trans hi.bound) y hy (hy'.trans ht)).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_one _) a.i.variance_pos)

def chordMassPrice (β R : ℝ) := (4*(5*R+1)+120/β)*(2*Real.pi)^2

theorem paid_mass (h : AcrossMass W φ m m' B (5*R+1) J L)
    (hu : β ≤ 1/100000000) (hr : 0 < R)
    (hx : Trajectory.Body.Safe β J L x) (hz : Trajectory.Body.Safe β J L z) (he : x.2 = z.2)
    (h₁ : Through (v.sample x) P (-β*L) R) (h₂ : Through (v'.sample z) P (-β*L) R) :
    |x.1-z.1| ≤ chordMassPrice β R/L * Real.exp (2*β*L) := by
  have hb : 2*β ≤ 1 := by linarith only [hu]
  obtain ⟨i,hi⟩ := v.face hx hb le_rfl (by linarith only [v.pos])
  obtain ⟨j,hj⟩ := v'.face hz hb le_rfl (by linarith only [v'.pos])
  have hh := h.2.2 x z _ _ _ i j hx hz he (.inl ⟨v,rfl⟩) (.inl ⟨v',rfl⟩) hi hj le_rfl
    (face_prefix le_rfl hi h₁) (face_prefix le_rfl hj h₂)
  have hc : ((Real.exp (-β*L))^2)⁻¹ = Real.exp (2*β*L) := by
    rw [sq,←Real.exp_add,←Real.exp_neg]
    congr 1
    ring
  rw [hc] at hh
  have hβ := q.beta
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [chordMassPrice,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (variance_window hx.strength v.pos).2 (by positivity)

theorem chord_mass_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ R J : ℝ, 0 < R →
      ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m' B L) {x z : State},
        N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x → Trajectory.Body.Safe β J L z →
        x.2 = z.2 → Through (v.sample x) P (-β*L) R → Through (v'.sample z) P (-β*L) R →
        (Real.exp (-N/100))^2*|x.1-z.1| ≤ Real.exp (-N/100) := by
  filter_upwards [paper_mass_across W φ hu] with B h
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' R J hr
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp
    (h q q' m m' d hh hd hδ d' hh' hd' hδ' (5*R+1) J (by positivity))
  filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop (chordMassPrice β R),
    eventually_gt_atTop (0:ℝ)] with N h₀ hk hn
  intro L v v' x z hl hl' hx hz he ht ht'
  have hh := paid_mass (hL L (h₀.trans hl)) hu hr hx hz he ht ht'
  have hu' := hh.trans (mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one v.pos).mpr (hk.trans hl)))
  refine (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)).trans ?_
  rw [sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hu v.pos.le,hl',hn]

end Gauge
end Critical.Shield.Method.Vary
