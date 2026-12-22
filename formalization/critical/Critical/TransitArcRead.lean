import Critical.TransitArcBoth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

variable {t : Launch W i b}

theorem arc_direct (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hc : (p.run i hi (hj.trans_lt hl)).GateCourse t A J H r)
    (ha : Arrived t (p.run i hi (hj.trans_lt hl)).observations A (i.last-j) {x})
    (ht : Trace W φ m e B J b.B R T D r j κ F)
    (hv : (p.installed f A z J).valid i x j)
    (he : RegularEdge d.s.β D j ((p.installed f A z J).record i x)) :
    DirectMeter W φ e B R T (24*κ) j ((p.installed f A z J).record i x) := by
  let w := (p.installed f A z J).record i x
  have h₀ : 0 ≤ allowance κ (scale j) := by unfold allowance; positivity
  obtain ⟨hl₀,hu,hd⟩ := p.arc_between A hi hj hl hc ha ht.travel h₀
  obtain ⟨hw,hw'⟩ := p.arc_states f A z hi hj hl hv
  rw [← hw] at hl₀ hd
  rw [← hw'] at hu hd
  intro g g' a a' ha ha'
  have h₁ := ht.lower g (w j) he.1 hl₀ _ ha
  have h₂ := ht.upper g' (w (j+1)) he.2 hu _ ha'
  have h₃ := (dist_triangle _ _ _).trans (add_le_add h₁ hd)
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ _).trans ((add_le_add h₃ h₂).trans
    (by unfold allowance;linarith only [Real.exp_pos (-(8*(24*κ))*scale j)]))

theorem arc_top (hi : 1 ≤ i.length) (hk : k < i.last)
    (hc : (p.run i hi hk).GateCourse t A J H r)
    (hκ : 0 < κ)
    (ht : Trace W φ m e B J b.B R T D r i.last κ F)
    (hw : ∀ x ∈ Critical.Shooting.points (b.ends i), |t.F x| ≤ b.B →
      Trajectory.Body.Safe d.s.β J (scale i.last) (p.vertexState i x i.last) ∧
      ‖kinetic (p.vertexState i x i.last)‖ ≤ z.D/scale i.last ∧ p.TopClock f A z J i x)
    (g : Gauge W φ e B (scale i.last)) :
    ∃ Z : Fast, ∀ x ∈ Critical.Shooting.points (b.ends i), |t.F x| ≤ b.B →
      let w := (p.installed f A z J).record i x i.last
      Ends (d.s.β/2) D i.last w w →
      ∀ a, g.grounded R T w (Gauge.project (scale i.last) (g.readings (scale i.last))) a →
        ‖a-Z‖ ≤ Real.exp (-(4*κ)*scale i.last) := by
  obtain ⟨Z,hZ⟩ := ht.launch i hi rfl
  refine ⟨Z,?_⟩
  intro x hx hx' w he a hg
  have ha : Arrived t (p.run i hi hk).observations A 0 {x} :=
    arrived_zero (singleton_subset_iff.mpr hx) (fun u hu => by rwa [mem_singleton_iff.mp hu])
  obtain ⟨he₀,h₁,h₂⟩ := Span.cut ht.travel hc ha le_rfl (by linarith only [scale_pos i.last])
  obtain ⟨hs,hm,_⟩ := hw _ hx hx'
  have hw : state i.last w = (p.run i hi hk).upperState hi hk x :=
    (p.installed_agree f A z (J:=J) hi hk.le le_rfl (fun h => (lt_irrefl _ h).elim)).trans
      ((p.snapshot_eq hs (fun _ => hm)).trans (p.vertex_top hi hk x))
  rw [← hw] at h₁ h₂
  have h₃ := ht.lower g w he h₁ a hg
  have h₄ := (dist_triangle _ _ _).trans (add_le_add h₂ (hZ x he₀))
  have h₅ : Real.exp (-(8*(24*κ))*scale i.last) ≤ Real.exp (-(4*κ)*scale i.last) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hκ]) (scale_pos i.last).le)
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans ((add_le_add h₃ h₄).trans
    (by unfold allowance;linarith only [h₅,Real.exp_pos (-(4*κ)*scale i.last)]))

end Batch
end Critical.Shield.Method.Vary
