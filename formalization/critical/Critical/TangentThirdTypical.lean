import Critical.TangentThirdAssemble
import Critical.TangentThirdModerate

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3TypicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3TypicalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def Typical (P : ProbabilityMeasure Ω) (t : ℝ) (n : ℤ) (F : Ω → Prop) : Prop :=
  ∃ E, MeasurableSet E ∧ Scale t n ((P : Measure Ω).real E) ∧ ∀ z ∉ E, F z

variable {F₀ G₀ : Ω → Prop}

theorem Typical.routine (h : Typical P t n F₀) (hn : n ≤ -8192) : Routine P t F₀ := by
  obtain ⟨E,hs,hb,hr⟩ := h
  exact ⟨E,hs,(hb.widen hn).le,hr⟩

theorem Typical.mono (h : Typical P t n F₀) (he : ∀ z, F₀ z → G₀ z) : Typical P t n G₀ := by
  obtain ⟨E,hs,hb,hr⟩ := h
  exact ⟨E,hs,hb,fun z hz => he z (hr z hz)⟩

theorem Typical.pair (h : Typical P t n F₀) (k : Typical P t m G₀) :
    Typical P t (max n m + 1) (fun z => F₀ z ∧ G₀ z) := by
  obtain ⟨E,hs,hb,hr⟩ := h
  obtain ⟨D,hd,hc,hp⟩ := k
  exact ⟨E∪D,hs.union hd,((hb.add hc (l:=max n m+1) (by omega) (by omega)).shrink
    measureReal_nonneg (measureReal_union_le _ _)),fun z hz =>
    ⟨hr z (fun he => hz (.inl he)),hp z (fun he => hz (.inr he))⟩⟩

theorem typical_bulk (h : Bulk P Λ (t^(4:ℤ))) (ht : 2 ≤ t) :
    Typical P t (-8200) (fun z => Λ z ≤ t^(1024:ℤ)) := by
  have hp := zero_lt_two.trans_le ht
  let R := t^(1024:ℤ)
  have hr : 0 < R := by unfold R;positivity
  let E := {z | R ≤ Λ z}
  refine ⟨E,measurableSet_le measurable_const h.meas,
    ⟨ht,measureReal_nonneg,?_⟩,fun z hz => (not_le.mp hz).le⟩
  have hh := (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun z => sq_nonneg (Λ z^6)) h.sixth.int ((R^6)^2)).trans h.sixth.bound
  have hs : E ⊆ {z | (R^6)^2 ≤ (Λ z^6)^2} := by
    intro z hz
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hr.le hz _) _
  have hx := ((mul_le_mul_of_nonneg_left (show (μ).real E ≤ (μ).real _ from measureReal_mono hs)
    (sq_nonneg _))).trans hh
  refine le_of_mul_le_mul_left (hx.trans ?_) (by positivity)
  unfold R
  rw [← zpow_natCast (t^(4:ℤ)),← zpow_mul,← zpow_natCast (t^(1024:ℤ)),← zpow_mul,
    sq,sq (t^((1024:ℤ)*↑(6:ℕ))),← zpow_add₀ hp.ne',← zpow_add₀ hp.ne',← zpow_add₀ hp.ne']
  exact zpow_le_zpow_right₀ (one_le_two.trans ht) (by decide)

theorem typical_quiet {R K : ℝ} (h : Quiet P U R K (t^n)) (ht : 2 ≤ t) (x : UnitTorus) :
    Typical P t n (fun z => ∀ v, Shield.Alarm.Inside v x R → ‖U z v‖ ≤ K*‖v‖) := by
  obtain ⟨E,hs,hb,hr⟩ := h x
  exact ⟨E,hs,⟨ht,measureReal_nonneg,hb⟩,fun z hz _ hv => hr z hz hv⟩

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
