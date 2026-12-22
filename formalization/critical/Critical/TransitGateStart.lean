import Critical.TransitGateTest

noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance transitGateStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)} {s₁ : Mesh q.half.setup M (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}



variable {R : ℝ}


open MeanPath

theorem cut_first {T : ℝ} (hr : 0 < R) (hT : N ≤ T)
    {r₂ : Mesh q.setup T (micro L B ρ)}
    (hb : ∀ j ≤ r₁.k, ∀ t ∈ r₁.arc j,
      |heightAt (physical W φ m L B N ρ c x hG hn r₁) P j t| < 4*R*ρ.variance)
    (he : |heightAt (physical W φ m L B T ρ c x hG hn r₂) P r₂.k (r₂.logPoint r₂.k)| ≤
      R*ρ.variance) :
    Small P R (physical W φ m L B T ρ c x hG hn r₂) := by
  let a := physical W φ m L B T ρ c x hG hn r₂
  have hs : Stop a P (4*R*a.i.variance) r₂.k (r₂.logPoint r₂.k) := by
    refine ⟨le_rfl,r₂.arc_left _,?_,?_,fun h => (lt_irrefl _ h).elim⟩
    · intro i hi t ht
      have hu := mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 2)
      unfold a
      rw [height (s₁ := twice r₁) (m := m) (W := W) (φ := φ) (hG := hG)
        (hn := hn) (r₁ := r₂) (x := x) (c := c) hu hi t]
      rw [← same_height (m := m) (W := W) (φ := φ) (hG := hG)
        (hn := hn) (r₁ := r₁) (x := x) (c := c) i t]
      exact hb i (common r₂ (twice r₁) hu hi).1 t (included r₂ (twice r₁) hu hi ht)
    intro t ht hl
    change t ∈ r₂.arc r₂.k at ht
    rw [r₂.last_arc,Set.mem_singleton_iff] at ht
    exact (not_lt.mpr ht.ge hl).elim
  have hc : |heightAt a P r₂.k (r₂.logPoint r₂.k) / a.i.variance| ≤ R := by
    rw [abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos]
    exact he
  change |reading a P R (4*R)| ≤ R
  rw [hs.reading_eq,Cap.clip,min_eq_right (by linarith only [(abs_le.mp hc).2,hr]),
    max_eq_right (by linarith only [(abs_le.mp hc).1,hr])]
  exact hc

end Critical.Shield.Method.Half

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateStartBatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

open MeanPath


variable {p f A} {u U : ℝ}

theorem GateTests.first_start (h : p.GateTests f A u U J) :
    ∀ᶠ i in Cutoff.approach u,
      (p.installed f A z J).FirstStart φ W d B s m ((3/2)*b.B) i := by
  filter_upwards [h,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with i ⟨hn,r₁,r₂,hb,he,_⟩ hi
  have ht : i.stopLength 1 ≤ scale i.last := by
    rw [Cutoff.stopLength]
    linarith only [(i.dyadic hi).2]
  exact ⟨hn,r₂,Half.cut_first (mul_pos (by norm_num) b.pos.1) ht hb (he _ le_rfl _ (r₂.arc_left _))⟩

end Batch
end Critical.Shield.Method.Vary

