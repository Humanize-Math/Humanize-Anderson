import Critical.SpatialTotalPhysical
import Critical.SpatialTotalPrefix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalMatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 94000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}


variable {k : ℕ}

def AgreesAt (k : ℕ) := ∀ j < k, h.stage j = h.frozenStage j

theorem agreed_prefix (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hj : j < s.grid.k) (ht : s.grid.logPoint (j+1) < -β*(-w.1))
    (hz : h.stage j = h.frozenStage j) :
    (v.sample w.2.1).pre j = (v.lockedSample w.2.1).pre j := by
  obtain ⟨_,he',_⟩ := h.prefix_link v hl he hj ht
  have hh := h.matched_physical v hl he hj.le (s.grid.arc_right j) ht
  exact hh.2.1.trans (hz.trans he'.symm)

private theorem shared_tests {a : Course (Space Ω) m}
    (b : ℕ → Modes.Sample (Space Ω))
    (he : ∀ j < k, a.pre j = b j)
    {κ H : ℝ} (hh : LockedTests W φ a k κ H) :
    LockedTests (m:=m) W φ {a with pre := b} k κ H := by
  let c : Course (Space Ω) m := {a with pre := b}
  have hb (j) (hj : j < k) (u : Fin (a.r.tiles j).n) : a.site j u = c.site j u := by
    unfold Course.site
    rw [he j hj]
  have hp (j) (hj : j < k) : c.trusted (supply P) j := by
    intro u
    rw [←hb j hj u]
    exact hh.trusted j hj u
  refine ⟨hp,?_⟩
  intro j hj hj' u _ A hA
  refine hh.forbid j hj hj' u A ⟨fun i hi => hh.trusted i (hi.trans hj), hA.2.1, hA.2.2.1,?_⟩
  have h₁ := hA.2.2.2
  simp only [Visit.site] at h₁ ⊢
  rw [hb j hj u]
  exact h₁

theorem agreed_test (v : Gauge W φ m B (-w.1)) (hk : k ≤ s.grid.k)
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊) (ht : s.grid.logPoint k < -β*(-w.1))
    (hz : h.AgreesAt k) {κ H : ℝ} (hh : LockedTests W φ (v.sample w.2.1) k κ H) :
    LockedTests W φ (v.lockedSample w.2.1) k κ H := by
  have hs := shared_tests (v.lockedSample w.2.1).pre
    (fun j hj => h.agreed_prefix v hl he (hj.trans_le hk) ((s.grid.logPoint_mono hj).trans_lt ht)
      (hz j hj)) hh
  exact hs

theorem agreed_at (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hj : j < s.grid.k) (ht : s.grid.logPoint (j+1) < -β*(-w.1))
    (hz : h.stage j = h.frozenStage j) {rates : Contact.Rates}
    (ho : ObservedRecord W φ q m 2 B J rates (v.sample w.2.1) j) :
    h.PrefixAt j 2 J (rates.height φ β J) (-w.1) := by
  let a := v.sample w.2.1
  obtain ⟨ha,hb,hc⟩ := h.matched_physical v hl he hj.le (s.grid.arc_right j) ht
  have hd : Real.exp (s.grid.logPoint (j+1))^2 = s.grid.t (j+1) := by
    rw [Mesh.logPoint,min_eq_left (show j+1 ≤ s.grid.k from hj),Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le]
  refine ⟨a, s.grid.logPoint (j+1),v.at_length _,hb.trans hz,hc,hd,ho.1,ha,ho.2.1,?_⟩
  have hy := ha.2
  have hf := ho.2.2
  exact ⟨fun i hi => hf i (by omega),fun y hy _ => hf j (by omega) y hy,
    (hf j (by omega) _ hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

